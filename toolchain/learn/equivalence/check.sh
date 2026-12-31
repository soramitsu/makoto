#!/bin/sh
# kernel_rejects_a_changed_writeback_after_generation
# Usage: sh check.sh MAKOTO_SEED MAKOTOC
set -eu
test "$#" = 2 || exit 2
seed=$1
front=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-lean-writeback.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
lean=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.30.0/bin/lean
unset LEAN_PATH
"$lean" --version > "$tmp/version"
grep -Fq 'Lean (version 4.30.0,' "$tmp/version"

sh "$root/toolchain/maintainer/reference-input.sh" "$here/main.mkt" "$tmp/src" \
    bytes decimal json hex little_endian byte_writer -- shape theorem > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/emit.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then set -- -fsanitize=address,undefined -fno-sanitize-recover=all; fi
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" "$tmp/emit.c" -o "$tmp/emit"
mkdir "$tmp/std" "$tmp/check"
cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
generate() {
    "$front" emit-core --std "$tmp/std" "$1" > "$tmp/core"
    "$tmp/emit" < "$tmp/core"
}
kernel() {
    (cd "$tmp/check" && "$lean" -j1 -Ddebug.skipKernelTC=false -DwarningAsError=true Comparison.lean)
}
file=$tmp/check/Comparison.lean
for name in guard nested; do
    cp -R "$here/$name" "$tmp/$name"
    generate "$tmp/$name" > "$tmp/$name.lean"
    cp "$tmp/$name.lean" "$file"
    kernel > "$tmp/good" || { cat "$tmp/good" >&2; exit 1; }
    grep -Fq "'MakotoProof.equivalent' depends on axioms:" "$tmp/good"
    if grep -q sorryAx "$tmp/good"; then exit 1; fi
done

# Bypass generation. Keep L, the returned counter and the call count intact.
awk '
    /^def R \(h : Helpers\)/ { right++ }
    $0 == "  some (tick, v2, v1)" {
        if (right) { changed++; $0 = "  some (tick, v2, v1 + 1)" }
        else { left++ }
    }
    { print }
    END { if (left != 1 || right != 1 || changed != 1) exit 1 }
' "$tmp/guard.lean" > "$file"
if kernel > "$tmp/bad" 2>&1; then
    echo 'Lean accepted the changed mutable writeback' >&2
    exit 1
fi
grep -Eq 'omega|unsolved goals' "$tmp/bad" || { cat "$tmp/bad" >&2; exit 1; }
grep -Fq 's + 1 = s' "$tmp/bad" || { cat "$tmp/bad" >&2; exit 1; }

# Helper bodies are opaque. Two different checked implementations must
# yield the same statement, even though they write different bytes.
sed 's/x = 0; false/x = x +% 1; i != 1/' "$here/guard/src/main.mkt" > "$tmp/guard/src/main.mkt"
if cmp -s "$here/guard/src/main.mkt" "$tmp/guard/src/main.mkt"; then exit 1; fi
generate "$tmp/guard" > "$tmp/other"
cmp "$tmp/guard.lean" "$tmp/other"

# Check that each comparison and both inner bounds come from Core.
grep -Fxq 'def Lguard (i n : U) : Bool := decide (i.val < n.val)' "$tmp/guard.lean"
grep -Fxq 'def Rguard (i n : U) : Bool := decide (i.val ≠ n.val)' "$tmp/guard.lean"
sed 's/while i != n/while i < n/' "$here/guard/src/main.mkt" > "$tmp/guard/src/main.mkt"
generate "$tmp/guard" > "$tmp/other"
grep -Fxq 'def Rguard (i n : U) : Bool := decide (i.val < n.val)' "$tmp/other"
sed 's/while j < 2/while j < 1/;s/while k < 2/while k < 0/' "$here/nested/src/main.mkt" > "$tmp/nested/src/main.mkt"
generate "$tmp/nested" > "$tmp/other"
grep -Fxq '  let row := Nat.repeat (inner h i) 0' "$tmp/other"
grep -Fxq '  Nat.repeat row 1 (true, tick, s)' "$tmp/other"

# A change to the entry itself must be accounted for before Lean runs.
refuse() {
    sed "/^fn preview(/,\$ $2" "$here/$1/src/main.mkt" > "$tmp/$1/src/main.mkt"
    "$front" emit-core --std "$tmp/std" "$tmp/$1" > "$tmp/core"
    rc=0
    "$tmp/emit" < "$tmp/core" > "$tmp/out" 2> "$tmp/err" || rc=$?
    test "$rc" = 1 && test ! -s "$tmp/out" || exit 1
    grep -qxF 'unsupported full-state comparison' "$tmp/err"
}
refuse guard 's/^    i$/    state = 0; i/'
refuse guard 's/ -> u8 {/ -> u8 requires n > 0 {/'
refuse nested 's/return count;/state.keep = 0; return count;/'
refuse nested 's/while k < 2/while k < 1/'
refuse nested 's/    count$/    n/'
echo 'kernel_rejects_a_changed_writeback_after_generation passed'
