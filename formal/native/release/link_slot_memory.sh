#!/bin/sh
# Regenerate SP depths and machine proposals for the saved return slot.
# Each receipt follows compilation and replay of all of its Lean modules.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() {
    echo 'usage: link_slot_memory.sh IMAGE OUT'
    echo '       link_slot_memory.sh --arguments CORE DIRECT IMAGE OUT'
    echo '       link_slot_memory.sh --tag-slots CORE DIRECT IMAGE OUT'
    echo '       link_slot_memory.sh --array-slots CORE IMAGE OUT'
    echo '       link_slot_memory.sh --calls CORE DIRECT ARGUMENTS IMAGE OUT'
    echo '       link_slot_memory.sh --aliases DIRECT ARGUMENTS IMAGE OUT'
    echo '       link_slot_memory.sh --models-only OUT'
}
bad() { usage >&2; exit 2; }
absolute() (CDPATH='' cd -- "$1" && pwd -P)
mode='' image='' out='' core='' direct='' arguments=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --models-only|--arguments|--calls|--aliases|--tag-slots|--array-slots)
            [ -z "$mode" ] || bad
            mode=${1#--}
            case "$mode" in
                array-slots) [ "$#" -ge 2 ] || bad; core=$2; shift ;;
                tag-slots) [ "$#" -ge 3 ] || bad; mode=tags; core=$2; direct=$3; shift 2 ;;
                arguments) [ "$#" -ge 3 ] || bad; core=$2; direct=$3; shift 2 ;;
                calls) [ "$#" -ge 4 ] || bad; core=$2; direct=$3; arguments=$4; shift 3 ;;
                aliases) [ "$#" -ge 3 ] || bad; direct=$2; arguments=$3; shift 2 ;;
            esac ;;
        -*) bad ;;
        *) if [ -z "$image" ]; then image=$1
           elif [ -z "$out" ]; then out=$1
           else bad
           fi ;;
    esac
    shift
done
if [ "$mode" = models-only ]; then
    [ -n "$image" ] && [ -z "$out" ] || bad
    out=$image
else
    [ -n "$image" ] && [ -n "$out" ] || bad
    if [ -n "$direct" ]; then direct=$(absolute "$direct"); fi
    if [ -n "$arguments" ]; then arguments=$(absolute "$arguments"); fi
fi
if [ "$mode" = array-slots ]; then
    exec sh "$native/release/array_read_progress.sh" --slots --image "$image" --core "$core" --out "$out"
fi
mkdir -p "$out"
out=$(absolute "$out")
work=$(mktemp -d "${TMPDIR:-/tmp}/slot-stack.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(absolute "$work")
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
# shellcheck source=formal/native/release/slot_stack/prepare.sh
. "$release/slot_stack/prepare.sh"
deps=$out${arguments:+:$arguments}${direct:+:$direct}
compile() {
    if [ "$#" = 2 ]; then cp "$2" "$out/$1.lean"; fi
    sh "$release/guard_observer/compile.sh" "$out/$1.lean" "$out" "$deps"
}
models() {
    compile Flow "$native/Flow.lean"
    { echo 'import Flow'; cat "$release/guards.lean.inc"; } >"$out/GuardModel.lean"
    compile GuardModel
    compile LinkRegister "$release/link_register.lean.inc"
    compile LinkSlotMemory "$release/link_slot_memory.lean.inc"
}
if [ "$mode" = models-only ]; then models; exit 0; fi
cp "$image" "$work/image"
if [ -n "$core" ]; then cp "$core" "$work/core"; fi
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
# Tagged payloads use a separate Core pin and call observer.
if [ "$mode" = tags ]; then
    stack=${MAKOTO_SLOT_STACK:-$(literal_build release/slot_stack)}
    tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    calls=${MAKOTO_CHECKED_CALLS:-$(literal_build checked_calls)}
    paths=${MAKOTO_SLOT_PATHS:-$(literal_build release/slot_paths)}
    cd "$work"
    ln -s "$out" out
    "$reader" ranges image core >ranges
    "$tables" select core "$native/checked_calls/span.json" >selected
    "$calls" bind selected >ids
    "$paths" cases >cases
    "$stack" tag-requests >requests
    jq -c '.[]' requests >proposals
    while read -r row; do
        printf '%s' "$row" >request
        "$calls" tags request
        echo
    done <proposals >observed
    jq -s . observed >responses
    "$stack" tag-input >input
    "$paths" tags input "$release/slot_paths/tag_model.lean.inc" "$release/slot_paths/tag.lean.inc" >packet
    jq -erj '.[0]' packet >out/TagWriteSlots.lean
    compile TagWriteSlots
    "$stack" tags-result >receipt
    sed '1d' receipt >checked
    mv checked out/link-slot-tags.json
    head -n1 receipt
    exit 0
fi
stack_prepare
stack=$MAKOTO_SLOT_STACK
marks=$MAKOTO_LINK_MARKS
src=$release/link_marks
cd "$work"
ln -s "$release" release
ln -s "$out" out
if [ -n "$direct" ]; then ln -s "$direct" direct; fi
if [ -n "$arguments" ]; then ln -s "$arguments" arguments; fi
"$reader" index image >index
"$reader" linkage image >linkage
"$MAKOTO_RETURN_REPLAY" depths index linkage image >observed
head -n 1 observed >layout
sed -n '2p;2q' observed >environment
tail -n +3 observed >code
"$MAKOTO_LINKED_FLOW" batch environment code >annotations
"$MAKOTO_RETURN_REPLAY" pack layout annotations >depths

if [ -n "$core" ]; then
    "$stack" "check-$mode" >/dev/null
    machine=${MAKOTO_LITERAL_MACHINE:-$(literal_build release/literal_machine)}
    "$reader" ranges image core >ranges
    jq -cj '[.fns[].name]' core >names
    "$machine" symbol names >cache
    jq -nc --rawfile c cache '[$c]' >requests
    "$reader" code image requests >symbols
    "$stack" abi >abi
    "$marks" --abi abi >sizes
    "$stack" layout >named
fi
proposal() {
    jq -erj ".[$2]" packet >"$out/$1.lean"
    compile "$1"
}
batches() {
    jq -er ".[$2]|keys[]" packet >indices
    while read -r i; do
        jq -erj ".[$2][$i]" packet >"$out/$1$i.lean"
        echo "$1$i"
    done <indices >list
    xargs -n 1 -P "$3" sh -c 'sh "$1" "$2/$4.lean" "$2" "$3"' sh \
        "$release/guard_observer/compile.sh" "$out" "$deps" <list
}
publish() {
    "$stack" "$1-result" >receipt
    sed '1d' receipt >checked
    mv checked "$out/$2"
}
case "$mode" in
    '')
        models
        "$marks" image layout depths --stack >packet
        batches LinkSlotWords 0 3
        proposal AllLinkedStackWords 1
        compile LinkSlotMutationChecks "$src/LinkSlotMutationChecks.lean.inc"
        publish direct link-slot-memory.json ;;
    arguments)
        compile SlotArguments "$release/link_slot_memory_arguments.lean.inc"
        "$marks" image named depths "$src/StoreRoutine.lean.inc" --stores \
            "$src/PhysicalStore.lean.inc" "$src/FlagOrigins.lean.inc" >packet
        proposal SlotArgumentEnv 0
        batches SlotArgumentRoutines 1 2
        compile StoreEffects "$release/store_effects.lean.inc"
        compile SlotArgumentStore "$release/slot_argument_store.lean.inc"
        proposal ArgumentPhysicalStores 3
        proposal ConditionalCompareOrigins 5
        publish arguments link-slot-arguments.json ;;
    calls)
        compile SlotCallLoans "$release/link_slot_memory_calls.lean.inc"
        "$marks" image named depths "$src/CallRoutine.lean.inc" --calls >packet
        proposal SlotCallTypes 0
        batches SavedSlotCalls 1 2
        publish calls link-slot-call-loans.json
        mv receipt call-report
        "$marks" --joint out/link-slot-call-loans.json "$src/CallJoint.lean.inc" >joint
        mkdir -p out/joint
        deps=$out/joint:$deps
        cp "$release/slot_call_joint.lean.inc" out/joint/SlotCallJoint.lean
        jq -erj '.[1]' joint >out/joint/AllCallLoans.lean
        for name in SlotCallJoint AllCallLoans; do
            sh "$release/guard_observer/compile.sh" "$out/joint/$name.lean" "$out/joint" "$deps"
        done
        publish joint joint/call-footprints.json
        mv call-report receipt ;;
    aliases)
        "$stack" aliases >named
        "$marks" image named depths "$src/Aliases.lean.inc" --aliases >packet
        compile SlotStackAliases "$release/link_slot_memory_aliases.lean.inc"
        proposal LinkedStackAliases 1
        publish aliases link-slot-aliases.json ;;
esac
head -n1 receipt
