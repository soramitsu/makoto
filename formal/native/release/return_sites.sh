#!/bin/sh
# Replay the ABI and return-address obligations in their dependency order.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: return_sites.sh links|pairs|stores IMAGE OUT'
    echo '       return_sites.sh probes IMAGE GUARDS_JSON OUT'
    echo '       return_sites.sh frames IMAGE LINK_REGISTER_DIR OUT'
    echo '       return_sites.sh physical IMAGE REGISTERS PAIRS FRAMES GUARDS OUT'
    echo '       return_sites.sh loans SLOTS_DIR PROGRESS_DIR GUARDS_DIR'
}
bad() { usage >&2; exit 2; }
mode=${1:-}
case "$mode" in
    -h|--help) usage; exit 0 ;;
    links|pairs|stores) [ "$#" = 3 ] || bad; out=$3 ;;
    probes|frames) [ "$#" = 4 ] || bad; out=$4 ;;
    physical) [ "$#" = 7 ] || bad; out=$7 ;;
    loans) [ "$#" = 4 ] || bad; out=$2/physical-call-windows ;;
    *) bad ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/return-sites.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
tmp=$(CDPATH='' cd -- "$tmp" && pwd)
mkdir -p -- "$out"
out=$(CDPATH='' cd -- "$out" && pwd)
build() {
    name=${1##*/}
    mkdir "$tmp/$name"
    cp -R "$here/$1/Kamotsu.toml" "$here/$1/src" "$tmp/$name/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$name" build >&2
    echo "$tmp/$name/target/debug/$name"
}
compile() {
    if [ "$#" = 2 ]; then cp "$here/$2" "$out/$1.lean"; fi
    sh "$here/return_replay/compile.sh" "$out" "$1"
}
batches() {
    xargs -P "${RETURN_WORKERS:-2}" -n 1 sh "$here/return_replay/compile.sh" "$out" < "$tmp/list"
}
models() {
    compile Flow ../Flow.lean
    compile LinkRegister link_register.lean.inc
    if [ "$mode" != links ]; then
        { echo 'import Flow'; cat "$here/guards.lean.inc"; } > "$out/GuardModel.lean"
        compile GuardModel
    fi
}
# The checked lift emits a JSON header followed by a Lean module or
# a pair of sources. Preserve the module bytes including the final LF.
lift() {
    "$sites" "$1" "$tmp/image" "$tmp/layout" "$here/return_sites/$2.lean.inc" "$3" > "$tmp/packet"
    head -n 1 "$tmp/packet" > "$tmp/facts"
    tail -n +2 "$tmp/packet" > "$4"
}
stores() {
    xcrun llvm-objdump --macho -d --no-show-raw-insn --print-imm-hex "$tmp/image" > "$tmp/listing"
    lift stores StoreMutations "$tmp/listing" "$tmp/sources"
    jq -ej '.[0]' "$tmp/sources" > "$out/StoreImage.lean"
    jq -ej '.[1]' "$tmp/sources" > "$out/StoreMutations.lean"
    compile StoreImage
    compile StoreMutations
}
export LEAN_PATH="$out"
: > "$tmp/empty"
if [ "$mode" != loans ]; then cp -- "$2" "$tmp/image"; fi
controller=${MAKOTO_RETURN_REPLAY:-$(build return_replay)}
if [ "$mode" != links ]; then sites=${MAKOTO_RETURN_SITES:-$(build return_sites)}; fi
if [ "$mode" != loans ]; then
    reader=${MAKOTO_IMAGE_READER:-$(build ../image)}
    "$reader" index "$tmp/image" > "$tmp/index"
    "$reader" linkage "$tmp/image" > "$tmp/linkage"
    if [ "$mode" = links ] || [ "$mode" = pairs ]; then
        flow=${MAKOTO_LINKED_FLOW:-$(build ../linked_flow)}
        "$controller" depths "$tmp/index" "$tmp/linkage" "$tmp/image" > "$tmp/observed"
        head -n 1 "$tmp/observed" > "$tmp/layout"
        sed -n '2p;2q' "$tmp/observed" > "$tmp/env"
        tail -n +3 "$tmp/observed" > "$tmp/code"
        "$flow" batch "$tmp/env" "$tmp/code" > "$tmp/annotations"
        "$controller" pack "$tmp/layout" "$tmp/annotations" > "$tmp/depths"
    else
        "$controller" layout "$tmp/index" "$tmp/linkage" "$tmp/image" > "$tmp/layout"
    fi
fi
case "$mode" in
    links)
        report="link-register"
        marks=${MAKOTO_LINK_MARKS:-$(build link_marks)}
        "$marks" "$tmp/image" "$tmp/layout" "$tmp/depths" "$here/link_marks/LinkedReturn.lean.inc" > "$tmp/modules"
        jq -ej '.[0]' "$tmp/modules" > "$out/LinkImage.lean"
        jq -ej '.[2]' "$tmp/modules" > "$out/LinkedReturn.lean"
        jq -ec '.[3]' "$tmp/modules" > "$tmp/facts"
        models
        compile LinkImage
        jq -er '.[1]|keys[]' "$tmp/modules" > "$tmp/indices"
        while read -r i; do
            jq -ej --argjson i "$i" '.[1][$i]' "$tmp/modules" > "$out/LinkRoutines$i.lean"
            echo "LinkRoutines$i"
        done < "$tmp/indices" > "$tmp/list"
        batches
        compile LinkedReturn ;;
    pairs)
        report="link-pairs"
        lift pairs PairImage "$tmp/depths" "$out/PairImage.lean"
        models
        compile LinkPair link_pair.lean.inc
        compile PairImage ;;
    stores)
        report="store-check"
        models
        compile LinkSlotMemory link_slot_memory.lean.inc
        compile StoreEffects store_effects.lean.inc
        stores ;;
    probes)
        report="probes"
        cp -- "$3" "$tmp/guards"
        lift probes StackProbes "$tmp/guards" "$out/StackProbes.lean"
        compile StackProbes ;;
    frames)
        report="call-frames"
        reg=$(CDPATH='' cd -- "$3" && pwd)
        export LEAN_PATH="$out:$reg"
        cmp "$reg/LinkRegister.lean" "$here/link_register.lean.inc"
        cmp "$reg/Flow.lean" "$here/../Flow.lean"
        cp "$reg/link-register.json" "$tmp/register"
        "$controller" batches "$tmp/layout" "$reg" > "$tmp/batches"
        head -n 1 "$tmp/batches" > "$tmp/layout"
        tail -n +2 "$tmp/batches" > "$tmp/jobs"
        lift frames PhysicalCalls "$tmp/register" "$out/PhysicalCalls.lean"
        compile CallFrames call_frames.lean.inc
        compile RegisterWrites register_writes.lean.inc
        jq -ec '.[]' "$tmp/jobs" > "$tmp/indices"
        while read -r request; do
            echo "$request" > "$tmp/request"
            n=$(jq -er '.batch' "$tmp/request")
            "$sites" registers "$tmp/empty" "$tmp/request" "$tmp/empty" "$tmp/empty" > "$out/Writes$n.lean"
            echo "Writes$n"
        done < "$tmp/indices" > "$tmp/list"
        batches
        compile PhysicalCalls ;;
    physical)
        report="physical-returns"
        reg=$(CDPATH='' cd -- "$3" && pwd)
        pair=$(CDPATH='' cd -- "$4" && pwd)
        frame=$(CDPATH='' cd -- "$5" && pwd)
        guard=$(CDPATH='' cd -- "$6" && pwd)
        export LEAN_PATH="$out:$frame:$pair:$reg:$guard"
        cp "$reg/link-register.json" "$tmp/register"
        cp "$pair/link-pairs.json" "$tmp/pair"
        cp "$frame/call-frames.json" "$tmp/frame"
        cp "$pair/GuardModel.lean" "$tmp/pair-guard"
        cp "$guard/GuardModel.lean" "$tmp/live-guard"
        "$controller" physical "$tmp" > "$tmp/count"
        compile LinkSlotMemory link_slot_memory.lean.inc
        compile StoreEffects store_effects.lean.inc
        compile PhysicalReturns physical_returns.lean.inc
        stores
        compile StoreWriteback store_writeback.lean.inc
        "$sites" writes "$tmp/empty" "$tmp/count" "$here/return_sites/WritebackImage.lean.inc" "$tmp/empty" > "$out/WritebackImage.lean"
        compile WritebackImage
        compile LinkedStoreStep linked_store_step.lean.inc ;;
    loans)
        report="physical-call-loans"
        slots=$(CDPATH='' cd -- "$2" && pwd)
        progress=$(CDPATH='' cd -- "$3" && pwd)
        guard=$(CDPATH='' cd -- "$4" && pwd)
        physical=$progress/physical-returns
        calls=$slots/calls-complete
        joint=$calls/joint
        cp "$physical/physical-returns.json" "$tmp/physical"
        cp "$calls/link-slot-call-loans.json" "$tmp/abi"
        cp "$joint/call-footprints.json" "$tmp/coverage"
        reg=$("$controller" select "$progress" link-register.json "$tmp/physical")
        pair=$("$controller" select "$progress" link-pairs.json "$tmp/physical")
        frame=$("$controller" select "$progress" call-frames.json "$tmp/physical")
        cp "$reg/link-register.json" "$tmp/register"
        "$controller" loans "$tmp" > "$tmp/layout"
        "$sites" loans "$joint/AllCallLoans.lean" "$tmp/layout" "$tmp/empty" "$tmp/abi" > "$out/LinkedCallWindows.lean"
        export LEAN_PATH="$out:$physical:$frame:$pair:$reg:$guard/update:$joint:$calls:$slots/arguments-complete:$slots/direct-qualified"
        compile PhysicalCallLoans physical_call_loans.lean.inc
        compile LinkedCallWindows ;;
esac
"$controller" receipt "$mode" "$tmp" "$out" > "$tmp/cert"
# Publish on the output volume only after all checks have succeeded.
file=$(mktemp "$out/.return.XXXXXXXX")
if ! tail -n +2 "$tmp/cert" > "$file" || ! mv "$file" "$out/$report.json"; then
    rm "$file"
    exit 1
fi
if [ "$mode" != probes ]; then head -n 1 "$tmp/cert"; fi
