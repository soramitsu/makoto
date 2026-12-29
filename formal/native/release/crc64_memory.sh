#!/bin/sh
# Recompute both register and store traces from one linked image. Run the
# independent Lean checker on every generated module before publishing.
set -eu
usage() { echo 'usage: crc64_memory.sh [--copy-only] IMAGE DIRECT OUT'; }
bad() { usage >&2; exit 2; }
copy_only=false
image='' direct='' destination=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        --copy-only) copy_only=true ;;
        -h|--help) usage; exit 0 ;;
        -*) bad ;;
        *)
            if [ -z "$image" ]; then image=$1
            elif [ -z "$direct" ]; then direct=$1
            elif [ -z "$destination" ]; then destination=$1
            else bad
            fi ;;
    esac
    shift
done
[ -n "$destination" ] || bad
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
direct=$(CDPATH='' cd "$direct" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/crc64-memory.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
# shellcheck source=formal/native/crc64_machine/linked.sh
. "$native/crc64_machine/linked.sh"
symbol=_mk_crc64_xz_copy
crc64_collect
marks=${MAKOTO_LINK_MARKS:-$(literal_build release/link_marks)}
binding=${MAKOTO_CRC_BINDINGS:-$(literal_build release/crc_bindings)}
templates=$native/release/crc_bindings
models=$native/release/link_marks
model=$native/release/link_slot_memory_crc.lean.inc
stage=$work/proof
mkdir "$stage"

crc64_module() (
    cd "$native/../lean"
    export LEAN_PATH="$stage:$direct"
    if [ -d "$stage/machine" ]; then
        export LEAN_PATH="$LEAN_PATH:$stage/machine:$PWD/.lake/build/lib/lean"
    fi
    log=$stage/$1-axioms.log
    lean -j1 -DwarningAsError=true -R "$stage" -o "$stage/$1.olean" "$stage/$1.lean" > "$log" ||
        { cat "$log" >&2; exit 1; }
    if grep -E 'sorryAx|Lean\.ofReduceBool' "$log" >&2; then exit 1; fi
    leanchecker "$1"
)

"$reader" index "$work/image" > "$work/index"
"$machine" layout "$work/code" > "$work/layout"
"$binding" inventory "$work/code" "$work/index" "$work/meta" > "$work/inventory"
"$binding" layout "$work/code" "$work/layout" > "$work/plan"
jq -ejc '.window' "$work/plan" > "$work/window"
"$marks" --crc-vec "$work/code" "$work/window" "$models/CrcVector.lean.inc" \
    "$models/CrcBlock.lean.inc" > "$work/vector"
"$machine" stores "$work/code" "$work/table" "$work/meta" "$work/seed" > "$work/trace"
head -n 1 "$work/trace" > "$work/events"
tail -c "+$((1+$(wc -c < "$work/events")))" "$work/trace" > "$work/registers"
"$marks" --crc-edge "$work/code" "$work/events" "$models/CrcEdges.lean.inc" > "$work/scalar"
"$binding" footprint "$work/code" "$work/layout" "$work/image" "$work/inventory" \
    "$work/vector" "$work/scalar" "$model" > "$work/copy"
cp "$model" "$stage/CrcCopySlotModel.lean"
jq -ej '.[0]' "$work/vector" > "$stage/CrcCopyVector.lean"
jq -ej '.[0]' "$work/scalar" > "$stage/CrcCopyEdges.lean"
for module in CrcCopySlotModel CrcCopyVector CrcCopyEdges; do crc64_module "$module"; done
"$binding" copy-report "$work/copy" "$stage/CrcCopySlotModel.lean" "$stage/CrcCopyVector.lean" \
    "$stage/CrcCopyEdges.lean" > "$stage/link-slot-crc-copy.json"

if [ "$copy_only" = true ]; then
    jq -er '[.vector_stores,.scalar_stores,.scalar_classes]|join(" ")' "$work/copy" > "$work/summary"
else
    observation=mutations mode=controls
    crc64_verify
    mv "$out" "$stage/machine"
    "$binding" format "$work/report" > "$stage/machine/machine.json"
    jq -ejc '.scalar_paths' "$work/copy" > "$work/paths"
    "$binding" columns "$work/paths" "$work/registers" > "$work/forms"
    "$binding" assemble "$work/plan" "$work/vector" "$work/copy" "$work/forms" > "$work/tables"
    "$binding" memory "$work/code" "$work/tables" "$templates/CopyBytes.lean.inc" \
        "$templates/CopyBlock.lean.inc" "$templates/ScalarBytes.lean.inc" "$templates/EdgeRegisters.lean.inc" \
        "$templates/LaneImage.lean.inc" "$templates/StoreMutants.lean.inc" > "$work/pieces"
    jq -ejc '.lanes' "$work/plan" > "$work/lanes"
    "$binding" lanes "$work/code" "$work/lanes" "$templates/lanes.lean.inc" > "$stage/CrcLaneDecode.lean"
    cp "$native/release/crc64_memory.lean.inc" "$stage/CrcCopyMemory.lean"
    cp "$native/release/crc64_memory_affine.lean.inc" "$stage/CrcAffine.lean"
    cp "$native/release/crc64_memory_lane.lean.inc" "$stage/CrcLaneStep.lean"
    cp "$native/release/crc64_memory_result.lean.inc" "$stage/CrcCopyResult.lean"
    i=0
    for module in CrcCopyBytes CrcScalarBytes CrcEdgeRegs CrcLaneImage CrcStoreMutants; do
        jq -ej ".[$i]" "$work/pieces" > "$stage/$module.lean"
        i=$((i+1))
    done
    jq -ejc '.[5]' "$work/pieces" > "$work/changes"
    modules='CrcCopyMemory CrcCopyBytes CrcScalarBytes CrcAffine CrcEdgeRegs CrcLaneStep CrcLaneImage CrcLaneDecode CrcCopyResult CrcStoreMutants'
    set --
    for module in $modules; do
        crc64_module "$module"
        set -- "$@" "$stage/$module.lean"
    done
    "$binding" modules "$work/inventory" "$@" > "$work/completed"
    for module in $modules; do set -- "$@" "$stage/$module.olean"; done
    "$binding" compose "$work/code" "$work/layout" "$work/image" "$work/completed" "$work/vector" \
        "$work/scalar" "$model" "$work/copy" "$work/report" "$work/changes" "$@" \
        "$stage/machine/Crc64Image.olean" > "$work/complete"
    "$binding" format "$work/complete" > "$stage/crc64-copy-result.json"
    jq -er '[.theorem,.function_words,.scalar_classes]|join(" ")' "$work/complete" > "$work/summary"
fi
mkdir -p "$destination"
cp -R "$stage/." "$destination/"
cat "$work/summary"
