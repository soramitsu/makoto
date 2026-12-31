#!/bin/sh
# Check exact terms, then have the pinned kernel compare generated terms
# from real Core with independent definitions.
# Usage: sh lean-values-check.sh MAKOTO_SEED MAKOTOC
set -eu
test "$#" = 2 || exit 2
seed=$1
front=$2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-values.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
lean=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.30.0/bin/lean
unset LEAN_PATH
"$lean" --version > "$tmp/version"
grep -Fq 'Lean (version 4.30.0,' "$tmp/version"

sh "$root/toolchain/maintainer/reference-input.sh" "$here/lean_values.mkt" "$tmp/src" \
    bytes decimal json byte_writer little_endian hex json_value json_string utf8 -- \
    core_integer lean_terms lean_expr lean_places lean_term_tests lean_arrays > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/test.c"
build() {
    if [ "${SANITIZE:-0}" = 1 ]; then
        set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
    fi
    "${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types "$@" "$tmp/test.c"
}
build -DMAKOTO_TEST -o "$tmp/tests"
"$tmp/tests"
build -o "$tmp/emit"
mkdir "$tmp/std"
cp "$root/std/intrinsics.spec.mkt" "$tmp/std/"
cp -R "$here/helpers" "$tmp/helpers"
generate() {
    "$front" emit-core --std "$tmp/std" "$tmp/helpers" > "$tmp/core"
    "$tmp/emit" < "$tmp/core" > "$tmp/Values.lean"
}
kernel() {
    (cd "$tmp" && "$lean" -j1 -Ddebug.skipKernelTC=false -DwarningAsError=true Values.lean)
}
generate
kernel > "$tmp/good" || { cat "$tmp/good" >&2; exit 1; }
for theorem in copyField overflowGuard; do
    grep -Fxq "'$theorem' does not depend on any axioms" "$tmp/good"
done
# Lean 4.30.0's Vector.setIfInBounds itself uses propositional extensionality.
grep -Fxq "'vectorTerms' depends on axioms: [propext]" "$tmp/good"
# Swap the call arguments. The generated term must now write the opposite
# field and fail to reduce to the independently stated result.
sed 's/swap(&mut pair.x, &mut pair.y)/swap(\&mut pair.y, \&mut pair.x)/' \
    "$here/helpers/src/main.mkt" > "$tmp/helpers/src/main.mkt"
generate
if kernel > "$tmp/bad" 2>&1; then exit 1; fi
grep -Fq 'Tactic `rfl` failed' "$tmp/bad" || { cat "$tmp/bad" >&2; exit 1; }
grep -Fq 'is not definitionally equal to the right-hand side' "$tmp/bad"
rc=0
"$tmp/emit" </dev/null > "$tmp/out" 2> "$tmp/err" || rc=$?
test "$rc" = 1 && test ! -s "$tmp/out" || exit 1
grep -Fxq 'unsupported Lean value fixture' "$tmp/err"
echo 'Lean value tests passed'
