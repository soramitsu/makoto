#!/bin/sh
# Called inside failure_flow.sh's private image, Core and observer snapshot.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/../.." && pwd -P)
work=$PWD
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
mode=$1
out=$2
entries=${MAKOTO_GUARD_ENTRIES:-$(literal_build release/guard_entries)}
case "$mode" in
    initial)
        family=init
        initial=${MAKOTO_INITIAL_EFFECTS:-$(literal_build initial_effects)}
        writes=${MAKOTO_GUARD_WRITES:-$(literal_build release/guard_writes)}
        module=InitialGuard
        report='initial-guards.json' ;;
    frame)
        family=frame
        closed=${MAKOTO_FRAME_CLOSED:-$(literal_build frame_closed)}
        units=${MAKOTO_GUARD_UNITS:-$(literal_build release/guard_units)}
        reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
        echo '["_mk_crc64_xz_copy"]' >keys
        "$reader" code image keys >crc
        module=FrameGuardEffects
        report=frame-guards.json ;;
    sha-fixtures)
        family=sha
        units=${MAKOTO_GUARD_UNITS:-$(literal_build release/guard_units)}
        wrappers=${MAKOTO_SHA_WRAPPERS:-$(literal_build sha_wrappers)}
        module=ShaFixtureGuards
        report=sha-fixture-guards.json ;;
    digest|final)
        family=$mode
        windows=${MAKOTO_GUARD_WINDOWS:-$(literal_build release/guard_windows)}
        wrappers=${MAKOTO_SHA_WRAPPERS:-$(literal_build sha_wrappers)}
        if [ "$family" = digest ]; then
            initial=${MAKOTO_INITIAL_EFFECTS:-$(literal_build initial_effects)}
            "$initial" baselines core >baselines
            module=GuardDigest
        else
            module=FinalGuard
        fi
        report=$mode-guards.json ;;
    *) exit 2 ;;
esac
printf '%s' "$family" >kind
"$entries" jobs >requests
trace() {
    case "$family" in
        frame) "$closed" guard image core index ranges crc "$2" ;;
        sha) "$wrappers" "fixture-$1" image index links core ranges request "$2" ;;
        digest) "$wrappers" "digest-$1" image index links core ranges baselines request "$2" ;;
        final) "$wrappers" "final-$1" image index links request "$2" ;;
    esac
}
render() {
    case "$family" in
        sha|frame)
            src=release/guard_units
            if [ "$family" = frame ]; then prefix=Frame; else prefix=Closed; fi
            "$units" "$family" rows raw "$src/$prefix.lean.inc" "$src/$prefix.json.in" \
                "$src/${prefix}Mutation.lean.inc" "$src/${prefix}Mutation.json.in" ;;
        final)
            src=release/guard_windows
            "$windows" final rows raw "$src/Final.lean.inc" "$src/Final.json.in" \
                "$src/Padding.lean.inc" "$src/ZeroControl.lean.inc" ;;
        digest)
            src=release/guard_windows
            "$windows" digest rows raw "$src/Digest.lean.inc" "$src/Digest.json.in" \
                "$src/Output.lean.inc" "$src/Private.lean.inc" "$src/LoanControl.lean.inc" ;;
    esac
}
if [ "$family" = init ]; then
    "$initial" samples image core ranges index >samples
    "$entries" init >rows
    "$entries" raw >raw
    src=release/guard_writes
    "$writes" rows raw release/guard_indirect_final.lean.inc release/guard_indirect_init.lean.inc \
        "$src/Constructor.lean.inc" "$src/Mutation.lean.inc" "$src/Report.json.in" "$src/Mutation.json.in" >generated
else
    while read -r pc skip size metadata; do
        printf '%s' "$metadata" >request
        dd if=code of=raw bs=4 skip="$skip" count="$size" 2>dd.log || { cat dd.log >&2; exit 1; }
        if [ "$family" = frame ]; then trace guard request >trace; else trace guard raw >trace; fi
        "$entries" observations >rows
        render >generated
        "$entries" change >changed
        if [ -s changed ]; then trace overlap changed >"reason-$pc"; fi
        mv generated "packet-$pc"
        if [ "$family" = frame ]; then mv trace "trace-$pc"; fi
    done <requests
fi
"$entries" gather >complete
jq -erj '.source' complete >"out/$module.lean"
sh "$release/guard_observer/compile.sh" "$out/$module.lean" "$out"
cp "out/$module.lean" compiled
"$entries" result >receipt
sed '1d' receipt >checked
mv checked "out/$report"
head -n1 receipt
