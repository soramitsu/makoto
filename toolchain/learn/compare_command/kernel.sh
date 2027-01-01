#!/bin/sh
# Lean 4.30.0 accepts the theorems of ENGINE and refuses changed programs.
# Usage: sh kernel.sh ENGINE
# Needs the toolchain below ELAN_HOME, or ~/.elan. The command itself also
# replays the module with leanchecker and pins the toolchain.
set -eu
test "$#" = 1 || exit 2
engine=$1
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-compare.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
lean=${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.30.0/bin/lean
unset LEAN_PATH
"$lean" --version > "$tmp/version"
grep -Fq 'Lean (version 4.30.0,' "$tmp/version"
kernel() { (cd "$tmp" && "$lean" -j1 -Ddebug.skipKernelTC=false -DwarningAsError=true "$1") > "$tmp/log" 2>&1; }
accept() { # FILE
    kernel "$1" || { cat "$tmp/log" >&2; echo "kernel.sh: Lean refuses $1" >&2; exit 1; }
    grep -Eq "^'MakotoProof.equivalent' (does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])$" "$tmp/log" ||
        { cat "$tmp/log" >&2; echo "kernel.sh: other axioms for $1" >&2; exit 1; }
}
# The second program changes, and the theorem and its proof stay.
refuse() { # NAME TEXT OTHER_TEXT
    awk -v from="$2" -v to="$3" '/^def R/ { right = 1 } /^(def L|theorem|def total)/ { right = 0 }
        right { at = index($0,from); if (at) { $0 = substr($0,1,at-1) to substr($0,at+length(from)); changed++ } } { print }
        END { if (!changed) exit 1 }' "$tmp/$1.lean" > "$tmp/changed.lean" || { echo "kernel.sh: no text $2 in $1" >&2; exit 1; }
    if kernel changed.lean; then echo "kernel.sh: Lean accepts $1 with $3 for $2" >&2; exit 1; fi
    # It has to read the program and fail to prove the theorem.
    if grep -Eq 'unknown|expected|mismatch|synthesize' "$tmp/log" || ! grep -Eq 'unsolved goals|omega could not prove' "$tmp/log"; then
        cat "$tmp/log" >&2; echo "kernel.sh: Lean refuses the changed $1 for another reason" >&2; exit 1
    fi
}
for name in paired backedge fixed option strides; do
    "$engine" lean "$here/pairs/$name.json" test::left test::right "$tmp/$name.lean" > "$tmp/out"
    accept "$name.lean"
done
refuse paired 'v1 + (1 : BitVec 8)' 'v1 + (2 : BitVec 8)'
refuse strides 'let v1 := (0 : BitVec 8)' 'let v1 := (1 : BitVec 8)'
refuse option '(Sum.inr (v2, v3)) :' '(Sum.inr (v2, !v3)) :'
echo "Lean accepts 5 theorems and refuses 3 changed ones"
