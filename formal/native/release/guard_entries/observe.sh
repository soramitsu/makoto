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
# Bind each observer, model and template used in the complete update proof.
# Hash the same files again before publishing the combined receipt.
update_sources() (
    cd "$native"
    {
        printf '%s\n' Flow.lean core_axioms.lean.inc ShaUpdate.lean compression/check.sh \
            compression/Prelude.lean.inc update_effects/check.sh release/failure_flow.sh \
            release/literal_tools.sh release/guard_entries/observe.sh release/guard_observer/compile.sh \
            release/sha_loans.sh release/guards.lean.inc release/guard_indirect_sha.lean.inc \
            release/compose_sha.lean.inc
        for package in image linked_flow compression update_effects core_tables \
                release/return_replay release/guard_entries release/guard_observer \
                release/sha_loans release/guard_writes; do
            echo "$package/Kamotsu.toml"
            find "$package/src" -type f -name '*.mkt'
        done
        printf '%s\n' release/sha_loans/*.lean.inc release/sha_loans/*.json.in \
            release/guard_writes/*.lean.inc release/guard_writes/*.json.in
    } >"$work/inputs"
    "$observer" inventory "$work/inputs"
)

if [ "$mode" = updates ]; then
    observer=${MAKOTO_GUARD_OBSERVER:-$(literal_build release/guard_observer)}
    writes=${MAKOTO_GUARD_WRITES:-$(literal_build release/guard_writes)}
    update_sources >before
    sh "$release/sha_loans.sh" loans image core "$out" >/dev/null
    cp "$out/composition.json" loans
    "$entries" update-jobs >requests
    sh "$native/compression/check.sh" image core "$out/compression" >compressors
    sh "$native/update_effects/check.sh" image core "$out/updates" >updates
    { echo 'import Flow'; cat release/guards.lean.inc; echo; } >out/GuardModel.lean
    { echo 'import ShaLoans'; echo 'import GuardModel'; cat release/guard_indirect_sha.lean.inc; echo; } >out/GuardShaModel.lean
    check=$release/guard_observer/compile.sh
    sh "$check" out/GuardModel.lean "$out"
    sh "$check" out/GuardShaModel.lean "$out"
    src=release/guard_writes
    while read -r pc skip size data; do
        printf '%s' "$data" >request
        dd if=code of=raw bs=4 skip="$skip" count="$size" 2>dd.log || { cat dd.log >&2; exit 1; }
        "$writes" updates request raw "$src/Guarded.lean.inc" "$src/Overlap.lean.inc" \
            "$src/Indexed.lean.inc" "$src/Wider.lean.inc" "$src/Context.lean.inc" \
            "$src/Inventory.lean.inc" "$src/Site.json.in" "$src/Update.json.in" "$src/Overlap.json.in" >"packet-$pc"
        jq -erj '.[0]' "packet-$pc" >"out/GuardShaAt$pc.lean"
        sh "$check" "out/GuardShaAt$pc.lean" "$out"
    done <requests
    update_sources >after
    "$entries" update-result >receipt
    sed '1d' receipt >checked
    mv checked "$out/sha-guard.json"
    head -n1 receipt
    exit 0
fi

if [ "$mode" = units ]; then
    units=${MAKOTO_GUARD_UNITS:-$(literal_build release/guard_units)}
    "$entries" unit-jobs >requests
    MAKOTO_CLOSED_FIXTURES=${MAKOTO_CLOSED_FIXTURES:-$(literal_build closed_fixtures)}
    export MAKOTO_CLOSED_FIXTURES
    observe() {
        bash "$native/fixture_trace.sh" "$1" image core "$2"
    }
    observe units requests >traces
    "$entries" unit-edit >edit
    observe changed edit >changed-slot
    "$entries" unit-rows >rows
    "$entries" unit-body >raw
    "$units" rows raw release/guard_indirect.lean.inc release/guard_indirect_unit.lean.inc >generated
    jq -erj '.[1]' generated >out/UnitGuardWrites.lean
    sh "$release/guard_observer/compile.sh" "$out/UnitGuardWrites.lean" "$out"
    cp out/UnitGuardWrites.lean compiled
    "$entries" unit-result >receipt
    sed '1d' receipt >checked
    mv checked out/unit-guards.json
    head -n1 receipt
    exit 0
fi

# Replay only the optimized object candidate. The closed-call observer
# independently replays the Text fixture domains in its own directory.
text_object() (
    tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    object=${MAKOTO_TEXT_OBJECT:-$(literal_build text_object)}
    "$tables" select core "$native/text_object/core.json" ranges image >selected
    "$object" bindings index image >bindings
    "$object" optimized selected links bindings "$native/TextObject.lean.inc" >packet
    mkdir -p "$out/object"
    tail -n+2 packet >out/object/TextObjectCandidate.lean
    cd "$formal"
    export LEAN_PATH="$out/object:$formal/.lake/build/lib/lean"
    for module in TextCopy TextObject TextObjectCandidate; do
        dir=$native
        if [ "$module" = TextObjectCandidate ]; then dir=$out/object; fi
        lake env lean -DwarningAsError=true -R "$dir" -o "$out/object/$module.olean" "$dir/$module.lean"
    done
    lake env leanchecker TextObjectCandidate
)

case "$mode" in
    text)
        family=text
        windows=${MAKOTO_GUARD_WINDOWS:-$(literal_build release/guard_windows)}
        text_object
        sh "$release/text_fixture_progress.sh" --domains-only image core "$out/domains" >/dev/null
        module=TextGuard
        report=text-guards.json ;;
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
        text)
            src=release/guard_windows
            "$windows" text rows raw "$src/Text.lean.inc" "$src/TextFixture.lean.inc" "$src/Text.json.in" ;;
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
        if [ "$family" = text ]; then
            mv request rows
            render >"packet-$pc"
            continue
        fi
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
if [ "$family" = text ]; then
    deps="$out:$out/domains:$out/object:$formal/.lake/build/lib/lean"
    sh "$release/guard_observer/compile.sh" "$out/$module.lean" "$out" "$deps" plain
else
    sh "$release/guard_observer/compile.sh" "$out/$module.lean" "$out"
fi
cp "out/$module.lean" compiled
"$entries" result >receipt
sed '1d' receipt >checked
mv checked "out/$report"
head -n1 receipt
