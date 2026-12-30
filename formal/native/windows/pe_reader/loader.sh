#!/bin/sh
# Called by test.sh in a fresh directory after checking the eight proposals.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
cases=$1 entry=$2
cp "$here/../../../lean/lean-toolchain" .
version=$(sed 's|^leanprover/lean4:v||' lean-toolchain)
case $(lean --version) in
    "Lean (version $version,"*) ;;
    *) echo "expected Lean $version" >&2; exit 1 ;;
esac
LEAN_PATH=$(pwd -P)
export LEAN_PATH
check_module() {
    if ! lean -s 131072 -j 2 -o "$1.olean" "$1.lean" >log 2>&1 || grep -Fq 'warning:' log; then
        cat log >&2
        exit 1
    fi
    leanchecker "$1"
}
for module in Windows Arm64 X86 Raw PE; do
    cp "$here/../$module.lean" .
    check_module "$module"
done
cat >prelude <<'EOF'
open Windows
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
EOF
set --
for arch in x86_64 aarch64; do
    for n in 0 2 3 5; do
        set -- "$@" "$arch-imports_$n.expected"
    done
done
jq -s --rawfile prelude prelude '{prelude:$prelude, loaded:map({entry,code,pointers,data})}' "$@" >controls
"$cases" controls >PEControls.lean
check_module PEControls
for arch in x86_64 aarch64; do
    jq --arg arch "$arch" '{arch:$arch,mode:"program",name:"program",image:.[$arch].imports_5}' cases.json >request
    {
        printf 'import Lean\nimport PE\n'
        cat prelude
        "$entry" request
    } >source
    cp source Loaded.lean
    "$cases" "$arch-imports_5.expected" >>Loaded.lean
    # Replace the fixture RET with an instruction outside the model.
    jq '.name="edited" | .image |= (if .[1024:1026]=="c3" then
        .[:1024]+"cc"+.[1026:] else .[:1024]+"00000000"+.[1032:] end)' request >trap.json
    "$entry" trap.json >>Loaded.lean
    cat >>Loaded.lean <<'EOF'

def decodesEntry (file : Option Image) : Bool :=
  file.any fun p => (p.code p.entry).isSome

theorem changed_code : edited ≠ some parsed := by
  have h : decodesEntry edited ≠ decodesEntry (some parsed) := by decide +kernel
  exact fun eq => h (congrArg decodesEntry eq)
EOF
    check_module Loaded
    cp source Moved.lean
    jq '.entry+=4' "$arch-imports_5.expected" >moved
    "$cases" moved >>Moved.lean
    if lean -s 131072 -j 2 -o Moved.olean Moved.lean >log 2>&1; then exit 1; fi
    grep -Fq "declaration type mismatch, 'parsed_eq'" log
done
echo 'Replayed eight PE proposals and both entry edits through the pinned Lean loader.'
