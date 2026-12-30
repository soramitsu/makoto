#!/bin/sh
# Run each runtime control in a fresh pinned Lean directory. Validation
# requires both a quiet compiler and the independent kernel replay.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
win=$(dirname "$here")
lean=$(CDPATH='' cd "$win/../../lean" && pwd -P)
case $1 in /*) checker=$1 ;; *) checker=$PWD/$1 ;; esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/windows audit.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cd "$tmp"
cp "$lean/lean-toolchain" .
version=$(sed 's|^leanprover/lean4:v||' lean-toolchain)
case $(lean --version) in
    "Lean (version $version,"*) ;;
    *) echo "Expected Lean $version" >&2; exit 1 ;;
esac
LEAN_PATH=$(pwd -P)
export LEAN_PATH
printf 'int answer(void) { return 42; }\n' >A.c
printf 'int answer(void); int main(void) { return answer() != 42; }\n' >B.c
leanc -O2 -c A.c B.c
leanc -O2 A.o B.o -o probe
./probe
check_module() {
    if ! lean -s 131072 -j 2 -o "$1.olean" "$1.lean" >log 2>&1 || grep -Fq 'warning:' log; then
        cat log >&2
        exit 1
    fi
    leanchecker "$1"
}
count=0
for module in Windows Arm64 X86 Raw PE Prefix Entries RuntimeTests ByteOrderTests ClockContracts \
        CoreSource CoreJson CoreBytes DecodeCommon DecodeSource CoreRefinement SourceRefinement \
        Sealed Interfaces CoreSourceTests Reader Packed FieldRules Symbolic Blocks PairStreams \
        ReadSchedules ReadExecution ReadTests WriteTrace WriteGraph WriteIndexed WriteInstructions \
        WriteCalls WriteSeek WritePlan WriteProof WriteSuccess CoreWriter DecodeWriter WriterRefinement \
        CoreWriterTests WriteTests DiagnosticPrefix DiagnosticGraph DiagnosticProof ControlRun \
        ReadControl RegisterUpdates DiagnosticTests StackPatch PatchRoot PatchInstruction PatchCall \
        PatchSeek PatchFrame PatchGraph Terminal PairFailures PairCoverage StackUpdates HandleCalls PatchTests; do
    case "$module" in
        CoreJson) cp "$lean/audit/NativeProof/CoreJson.lean" . ;;
        *) cp "$win/$module.lean" . ;;
    esac
    check_module "$module"
    if [ -s log ]; then cat log >&2; exit 1; fi
    count=$((count+1))
done
cp "$here/CoreEffects.lean.in" CoreEffects.lean
check_module CoreEffects
test "$("$checker" runtime CoreEffects.lean log)" = true
for edit in '1d' '1s/Quot.sound/sorryAx/' '25s/Classical.choice/Lean.ofReduceBool/'; do
    sed "$edit" log >bad
    if "$checker" runtime CoreEffects.lean bad >partial 2>error || [ -s partial ]; then exit 1; fi
done
echo "Replayed $count Windows modules and checked 25 declaration dependencies in Lean $version."
