#!/bin/sh
# Run the independent guard observer and the Lean tasks selected by Makoto.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
root=$(CDPATH='' cd -- "$native/../.." && pwd -P)
usage() {
    echo 'usage: failure_flow.sh [--mode flow] IMAGE OUT CONTROL GUARDS'
    echo '       failure_flow.sh --mode canaries IMAGE OUT'
    echo '       failure_flow.sh --mode reload IMAGE CORE OUT'
    echo '       failure_flow.sh --mode {initial,frame,sha-fixtures,final,digest,updates,units,text} IMAGE CORE OUT'
    echo '       failure_flow.sh --mode {bodies,normal} IMAGE CORE OUT GUARDS'
    echo '       failure_flow.sh --mode linked FLOW GUARDS CONTROL OUT'
    echo '       failure_flow.sh --mode typed FLOW LINKED GUARDS CONTROL OUT'
}
bad() { usage >&2; exit 2; }
absolute() (CDPATH='' cd "$1" && pwd -P)
unset image core control guards flow linked
mode=flow
n=$#
while [ "$n" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --mode=*) mode=${1#*=} ;;
        --mode)
            [ "$n" -gt 1 ] || bad
            shift
            n=$((n-1))
            mode=$1 ;;
        -*) bad ;;
        *) set -- "$@" "$1" ;;
    esac
    shift
    n=$((n-1))
done
case "$mode" in
    canaries) [ "$#" = 2 ] || bad; image=$1; out=$2 ;;
    initial|frame|sha-fixtures|final|digest|updates|units|text|reload) [ "$#" = 3 ] || bad; image=$1; core=$2; out=$3 ;;
    bodies|normal) [ "$#" = 4 ] || bad; image=$1; core=$2; out=$3; guards=$(absolute "$4") ;;
    flow) [ "$#" = 4 ] || bad; image=$1; out=$2; control=$(absolute "$3"); guards=$(absolute "$4") ;;
    linked) [ "$#" = 4 ] || bad; flow=$(absolute "$1"); guards=$(absolute "$2"); control=$(absolute "$3"); out=$4 ;;
    typed) [ "$#" = 5 ] || bad; flow=$(absolute "$1"); linked=$(absolute "$2"); guards=$(absolute "$3"); control=$(absolute "$4"); out=$5 ;;
    *) bad ;;
esac
mkdir -p "$out"
out=$(absolute "$out")
work=$(mktemp -d "$(dirname "$out")/.guards.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
observer=${MAKOTO_GUARD_OBSERVER:-$(literal_build release/guard_observer)}
if [ "$mode" = flow ]; then
    generator=${MAKOTO_GUARD_INVENTORY:-$(literal_build release/guard_inventory)}
else
    case "$mode" in
        initial|frame|sha-fixtures|final|digest|updates|units|text) ;;
        *) generator=${MAKOTO_GUARD_GOALS:-$(literal_build release/guard_goals)} ;;
    esac
fi
if [ "$mode" = bodies ]; then
    inventory=${MAKOTO_GUARD_INVENTORY:-$(literal_build release/guard_inventory)}
    writes=${MAKOTO_GUARD_WRITES:-$(literal_build release/guard_writes)}
    bodies=${MAKOTO_GUARD_BODIES:-$(literal_build release/guard_bodies)}
    "$bodies" start >"$work/started"
fi
if [ -n "${image:-}" ]; then
    reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
    lift=${MAKOTO_LINKED_FLOW:-$(literal_build linked_flow)}
    packer=${MAKOTO_RETURN_REPLAY:-$(literal_build release/return_replay)}
    cp "$image" "$work/image"
    if [ -n "${core:-}" ]; then cp "$core" "$work/core"; fi
fi
cd "$work"
ln -s "$release" release
ln -s "$out" out
if [ -n "${control:-}" ]; then ln -s "$control" control; fi
if [ -n "${guards:-}" ]; then ln -s "$guards" guards; fi
if [ -n "${flow:-}" ]; then ln -s "$flow" flow; fi
if [ -n "${linked:-}" ]; then ln -s "$linked" linked; fi

sources() (
    cd "$root"
    {
        printf '%s\n' formal/native/release/failure_flow.sh formal/native/release/guards.lean.inc \
            formal/native/Flow.lean formal/native/flow.sh formal/native/macho.py formal/native/core_binding.py \
            formal/native/release/literal_tools.sh formal/native/release/guard_observer/compile.sh
        for package in image linked_flow release/guard_goals release/guard_observer release/return_replay; do
            echo "formal/native/$package/Kamotsu.toml"
            find "formal/native/$package/src" -name '*.mkt' -type f
        done
        printf '%s\n' formal/native/release/guard_goals/GuardSequence.lean.inc \
            formal/native/release/guard_goals/GuardSite.json.in formal/native/release/guard_goals/GuardMutations.lean.inc
    } >"$work/inputs"
    "$observer" inventory "$work/inputs"
)

compile() (
    checker=$release/guard_observer/compile.sh
    if [ "$mode" = canaries ]; then
        dir=$out
        if [ "$1" = Flow ]; then dir=$native; fi
        sh "$checker" "$dir/$1.lean" "$out"
    elif [ "$mode" = reload ] || [ "$mode" = normal ] || [ "$mode" = bodies ]; then
        sh "$checker" "$out/$1.lean" "$out" "$2" plain
    else
        sh "$checker" "$out/$1.lean" "$out" "$2"
    fi
)

# Drain every running checker before publishing the receipt or starting
# a dependent module. Preserve the generator's job order.
first=''
drain() {
    if [ -n "$first" ]; then wait "$first"; first=''; fi
}
schedule() {
    if [ -z "$first" ]; then
        compile "$1" "$2" &
        first=$!
    else
        compile "$1" "$2" || { drain; exit 1; }
        drain
    fi
}

if [ -n "${image:-}" ]; then
    if [ "$mode" = canaries ]; then sources >before; fi
    if [ -n "${core:-}" ]; then "$reader" ranges image core >ranges; fi
    "$reader" index image >index
    "$reader" linkage image >links
    "$packer" depths index links image >packet
    head -n1 packet >layout
    sed -n '2p;2q' packet >environment
    tail -n+3 packet >code
    "$lift" batch environment code >marks
    "$packer" pack layout marks >depths
    check=observe
    if [ "$mode" = flow ]; then check=closed; fi
    "$observer" "$check" >observed
fi
case "$mode" in
    initial|frame|sha-fixtures|final|digest|updates|units|text)
        "$observer" reload >input
        MAKOTO_IMAGE_READER=$reader MAKOTO_GUARD_OBSERVER=$observer MAKOTO_LINKED_FLOW=$lift \
            MAKOTO_RETURN_REPLAY=$packer sh "$release/guard_entries/observe.sh" "$mode" "$out"
        exit 0 ;;
    bodies) "$observer" reload >input ;;
    *) "$observer" "$mode" >input ;;
esac
case "$mode" in
    canaries)
        package=$release/guard_goals
        "$generator" canaries input code depths "$package/GuardSequence.lean.inc" \
            "$package/GuardSite.json.in" "$package/GuardMutations.lean.inc" >generated
        "$observer" sites >confirmed
        { echo 'import Flow'; cat release/guards.lean.inc; echo; } >out/GuardModel.lean
        compile Flow "$out"
        compile GuardModel "$out"
        jq -erj '.[0]' generated >out/GuardSequences.lean
        compile GuardSequences "$out"
        jq -er '.[1]|keys[]' generated >indices
        while read -r i; do
            jq -erj ".[1][$i]" generated >"out/GuardEdges$i.lean"
            schedule "GuardEdges$i" "$out"
        done <indices
        drain
        jq -erj '.[2]' generated >out/GuardMutations.lean
        compile GuardMutations "$out"
        sources >after
        report=guards.json ;;
    reload)
        package=$release/guard_goals
        "$generator" reload input release/guard_indirect_reload.lean.inc >generated
        "$observer" canaries >requests
        "$generator" canaries requests code depths "$package/GuardSequence.lean.inc" \
            "$package/GuardSite.json.in" "$package/GuardMutations.lean.inc" >sequences
        "$observer" sequences >out/GuardSequences.lean
        cp "$native/Flow.lean" out/Flow.lean
        { echo 'import Flow'; cat release/guards.lean.inc; } >out/GuardModel.lean
        { echo 'import Flow'; cat release/compose_sha.lean.inc; } >out/ShaLoans.lean
        { echo 'import ShaLoans'; echo 'import GuardModel'; cat release/guard_indirect_sha.lean.inc; } >out/GuardShaModel.lean
        jq -erj '.source' generated >out/GuardReload.lean
        for module in Flow GuardModel ShaLoans GuardShaModel GuardSequences GuardReload; do
            compile "$module" "$out"
        done
        report=reload.json ;;
    bodies)
        "$bodies" jobs >requests
        while read -r pc skip size meta; do
            printf '%s' "$meta" >request
            dd if=code of=raw bs=4 skip="$skip" count="$size" 2>dd.log || { cat dd.log >&2; exit 1; }
            "$generator" sequence request raw release/guard_goals/GuardSequence.lean.inc >"sequence-$pc"
        done <requests
        "$bodies" scan >scan
        "$inventory" scan scan code >inventory
        "$bodies" updates >updates
        src=release/guard_writes
        while read -r pc skip size meta; do
            printf '%s' "$meta" >request
            dd if=code of=raw bs=4 skip="$skip" count="$size" 2>dd.log || { cat dd.log >&2; exit 1; }
            "$writes" updates request raw "$src/Guarded.lean.inc" "$src/Overlap.lean.inc" \
                "$src/Indexed.lean.inc" "$src/Wider.lean.inc" "$src/Context.lean.inc" "$src/Inventory.lean.inc" \
                "$src/Site.json.in" "$src/Update.json.in" "$src/Overlap.json.in" >"update-$pc"
        done <updates
        "$bodies" collect >collected
        "$bodies" claims >records
        "$inventory" claims records >claims
        "$bodies" proof >out/PackageGuardBodies.lean
        deps="$out:$guards/update:$guards/text/domains:$guards/text/object:$formal/.lake/build/lib/lean"
        compile PackageGuardBodies "$deps"
        report='package-guards.json' ;;
    normal)
        "$generator" normal input >generated
        "$observer" normal-jobs >plan
        i=0
        while read -r kind module; do
            group=$guards/$kind
            deps="$out:$group:$group/domains:$group/object:$guards/reload:$guards/final:$formal/.lake/build/lib/lean"
            jq -erj ".jobs[$i][1]" generated >"out/$module.lean"
            schedule "$module" "$deps" >"trace$i"
            i=$((i+1))
        done <plan
        drain
        # Preserve the order of the original Lean diagnostics.
        j=0
        while [ "$j" -lt "$i" ]; do cat "trace$j"; j=$((j+1)); done
        report=normal-guards.json ;;
    flow)
        package=$release/guard_inventory
        "$generator" flow input code "$package/FailureModel.lean.inc" "$package/FailureGate.lean.inc" \
            "$package/FailurePart.lean.inc" "$package/FailureExcluded.lean.inc" >generated
        "$observer" parts >parts
        deps="$out:$control:$guards/reload"
        cp release/failure_flow.lean.inc out/FailureFlow.lean
        compile FailureFlow "$deps"
        jq -erj '.[0]' generated >out/FailureModel.lean
        compile FailureModel "$deps"
        i=0
        while read -r module; do
            jq -erj ".[1][$i][1]" generated >"out/$module.lean"
            schedule "$module" "$deps"
            i=$((i+1))
        done <parts
        drain
        jq -erj '.[2]' generated >out/FailureExcluded.lean
        compile FailureExcluded "$deps"
        report=failure-flow.json ;;
    linked)
        "$generator" linked input >generated
        deps="$out:$flow:$control:$guards/reload:$formal/.lake/build/lib/lean"
        cp release/linked_guards.lean.inc out/GuardFetch.lean
        compile GuardFetch "$deps"
        jq -erj '.source' generated >out/ProtectedNoFailure.lean
        compile ProtectedNoFailure "$deps"
        report="linked-guards.json" ;;
    typed)
        "$generator" typed input >generated
        "$observer" jobs >plan
        i=0
        while read -r kind module; do
            group=$guards/$kind
            deps="$out:$linked:$flow:$guards/normal:$group:$group/domains:$group/object"
            deps="$deps:$guards/reload:$guards/final:$control:$formal/.lake/build/lib/lean"
            jq -erj ".jobs[$i][3]" generated >"out/$module.lean"
            schedule "$module" "$deps"
            i=$((i+1))
        done <plan
        drain
        report=failure-guard-contracts.json ;;
esac
if [ "$mode" = bodies ]; then
    "$bodies" result >receipt
else
    "$observer" "$mode-result" >receipt
fi
sed '1d' receipt >checked
mv checked "out/$report"
head -n1 receipt
