#!/usr/bin/env bash
# Recheck the source archive before accepting either pair of portable objects.
# The effects collector supplies an already replayed pair in its private stage.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")/.." && pwd -P)
native=$(cd "$here/.." && pwd -P)
# shellcheck source=../readers.sh
source "$here/readers.sh"
# shellcheck source=../span_bridge/operations.sh
source "$here/span_bridge/operations.sh"
# shellcheck source=../../release/literal_tools.sh
source "$native/release/literal_tools.sh"
# shellcheck source=../../release/string_evidence/objects.sh
source "$release/string_evidence/objects.sh"
formal=$(cd "$formal" && pwd -P)
lib=$formal/.lake/build/lib/lean
usage() {
    echo 'usage: verify.sh --span-replay PUBLIC WRITER EVIDENCE OUT' >&2
    echo '       verify.sh --span-transfer-replay PUBLIC OFUDA ARTIFACT OUT --kamotsu FILE --package DIR' >&2
    echo '                 [--evidence FILE] [--policy FILE --reviews DIR]' >&2
    exit 2
}
absolute() {
    if [[ $1 = /* ]]; then printf '%s\n' "$1"; else printf '%s/%s\n' "$PWD" "$1"; fi
}
mode=$1
shift
work=$(mktemp -d)
pending=
cleanup() {
    if [[ -n $pending ]]; then rm -f "$pending"; fi
    rm -rf "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd -P)
job=$work/job
mkdir "$job" "$work/cache"
checks=${MAKOTO_SPAN_CHECKS:-$(build_reader saniwa/span_checks)}
family=spans
case $mode in
    --span-replay)
        (( $# == 4 )) || usage
        previous=$(absolute "$3")
        publish=portable-spans.json ;;
    --span-transfer-replay)
        (( $# >= 4 )) || usage
        family=span-transfer
        publish=span-transfer.json
        "$checks" options "${@:5}" >"$work/options" || usage
        {
            IFS= read -r -d '' package
            IFS= read -r -d '' verifier
            IFS= read -r -d '' previous
            IFS= read -r -d '' policy
            IFS= read -r -d '' reviews
        } <"$work/options"
        verify=("$(absolute "$verifier")" --package "$(absolute "$package")" verify "$(absolute "$2")" "$(absolute "$3")")
        if [[ -n $policy ]]; then verify+=(--policy "$(absolute "$policy")" --reviews "$(absolute "$reviews")"); fi
        if [[ -n $previous ]]; then previous=$(absolute "$previous"); fi ;;
    --observe-span-effects)
        (( $# == 8 )) || usage
        cp "$1" "$job/image"
        cp "$2" "$job/core"
        cp "$3" "$job/ofuda"
        cp "$4" "$job/bundle"
        cp "$5" "$job/replay"
        mkdir -p "$6"
        controls=$(cd "$6" && pwd -P)
        report=$(absolute "$7")
        domain=$(absolute "$8") ;;
    *) usage ;;
esac

if [[ $mode != --observe-span-effects ]]; then
    suite=${MAKOTO_STRING_EVIDENCE:-$(literal_build release/string_evidence)}
    archive "$1" public
    public=$record_dir
    cp "$work/public" "$job/public"
    for name in image ofuda; do cp "$public/inputs/$name" "$job/$name"; done
    cp "$public/inputs/artifact" "$job/core"
    if [[ $family = span-transfer ]]; then
        if ! cmp -s "$2" "$job/ofuda" || ! cmp -s "$3" "$job/core"; then
            echo 'fresh source verification has different inputs' >&2
            exit 1
        fi
    else
        archive "$2" writer
        caller=$record_dir
        cp "$work/writer" "$job/writer"
    fi
    mkdir -p "$4"
    out=$(cd "$4" && pwd -P)
    stage=$(mktemp -d "$out/proofs-XXXXXXXX")
    controls=$stage/controls
    if [[ $family = span-transfer ]]; then
        KAMOTSU_JOBS=${KAMOTSU_JOBS:-10} "${verify[@]}" >"$stage/source-replay.log" 2>&1
        if ! cmp -s "$2" "$job/ofuda" || ! cmp -s "$3" "$job/core"; then
            echo 'fresh source verification has different inputs' >&2
            exit 1
        fi
        bash "$release/span_writer_result.sh" --callee "$1" "$stage"
        cp "$stage/callee/span-writer.json" "$job/callee"
    fi
fi

span_tools
MAKOTO_EVIDENCE_BUNDLE=${MAKOTO_EVIDENCE_BUNDLE:-$(build_reader saniwa/evidence_bundle)}
export MAKOTO_EVIDENCE_BUNDLE
export MAKOTO_IMAGE_READER=$image_reader MAKOTO_CORE_TABLES=$core_tables MAKOTO_CHECKED_CALLS=$checked_calls
export MAKOTO_SPAN_BRIDGE=$span_bridge MAKOTO_SPAN_PATHS=$span_paths MAKOTO_WRITER_TRACE=$writer_trace
export MAKOTO_WRITER_SOURCE=$writer_source MAKOTO_PORTABLE_GOALS=$portable_goals

publish_receipt() {
    [[ ! -d $2 ]] || exit 1
    pending=$(mktemp "$(dirname "$2")/.span.XXXXXXXX")
    cat "$1" >"$pending"
    mv -f "$pending" "$2"
    pending=
}
swap() {
    "$checks" exchange bundle >exchanged
    if sh "$here/native_evidence.sh" "$family" image core ofuda "$1/swapped" exchanged >attempt 2>swapped.err; then
        echo 'accepted exchanged caller objects' >&2
        exit 1
    fi
}
caller_controls() {
    mkdir -p "$controls"
    "$checks" caller-edits >edits
    for i in 0 1; do
        bash "$here/span_goals.sh" spans "$i.dylib" core >"$i.goal"
    done
    "$checks" counterexamples >SpanCounterexamples.lean
    cp SpanCounterexamples.lean "$controls/"
    sh "$release/guard_observer/compile.sh" "$controls/SpanCounterexamples.lean" "$controls" "$controls:$lib"
    if bash "$here/span_goals.sh" spans image changed.core >attempt 2>source.err; then
        echo 'accepted a changed failed-writer update' >&2
        exit 1
    fi
    swap "$controls"
    "$checks" observations >controls
}
caller_replay() {
    local revision
    revision=${MAKOTO_REVISION:-$(literal_build release/revision)}
    cp "$public/inputs/core" checked
    "$core_tables" source checked core ofuda "$public/inputs/source-replay.jsonl" >source-id
    "$suite" canonical checked >program
    "$suite" canonical core >./canonical
    "$core_tables" compare program canonical >transfer
    "$image_reader" linked image checked image core >links
    "$revision" binding source-id links transfer >signed
    "$checks" packet bind >binding
    "$checks" bind binding public image "$caller/EncoderSpan.lean" "$caller/EncoderSpan.olean" >/dev/null
    sh "$here/native_evidence.sh" spans image core ofuda "$stage/replay" "$previous" >replay
    cp "$stage/replay/native.a2.json" bundle
    "$checks" packet replay >pair
    "$checks" replay pair >/dev/null
    caller_controls
    "$checks" packet receipt "${stage##*/}" >./packet
    "$checks" receipt packet writer >record
}
transfer_replay() {
    local bridge=$stage/bridge dir=$stage/callee i
    "$checks" packet callee >binding
    "$checks" callee binding image callee.code >/dev/null
    if [[ -z $previous ]]; then
        sh "$here/native_evidence.sh" span-transfer image core ofuda "$stage/produce" >production
        previous=$stage/produce/native.a2.json
    fi
    sh "$here/native_evidence.sh" span-transfer image core ofuda "$stage/independent-replay" "$previous" >replay
    cp "$stage/independent-replay/native.a2.json" bundle
    "$checks" packet objects >pair
    "$checks" objects pair core >/dev/null
    MAKOTO_MODULE_IDENTITY=${MAKOTO_MODULE_IDENTITY:-$(literal_build release/module_identity)}
    export MAKOTO_MODULE_IDENTITY
    mkdir "$bridge"
    search=("$bridge" "$dir" "$public" "$public/full-word" "$lib" "$public/block" "$public/block/words")
    archive_compare "$job/public" "$public"
    archive_compare "$job/callee" "$dir"
    cp source SpanTransfer.lean
    cp SpanTransfer.lean "$bridge/"
    ( IFS=:; sh "$release/guard_observer/compile.sh" "$bridge/SpanTransfer.lean" "$bridge" "${search[*]}" )
    archive_objects "$bridge"
    cp "$work/objects" compiled
    "$checks" transfer-edits >edits
    for i in 0 1 2; do
        if bash "$here/span_goals.sh" span-transfer "$i.dylib" core >attempt 2>"$i.reason"; then
            echo 'accepted changed span transfer' >&2
            exit 1
        fi
    done
    swap "$stage"
    archive_compare "$job/public" "$public"
    archive_compare "$job/callee" "$dir"
    "$checks" packet summary "${stage##*/}" >./packet
    "$checks" summary packet bundle public callee >record
}

cd "$job"
if [[ $family = span-transfer ]]; then
    span_declarations "$job" bridge
    transfer_replay
else
    span_declarations "$job" spans
    if [[ $mode = --observe-span-effects ]]; then
        caller_controls
        "$checks" domain >scope
        publish_receipt controls "$report"
        publish_receipt scope "$domain"
        exit
    fi
    caller_replay
fi
"$checks" pretty record >complete
publish_receipt complete "$stage/$publish"
publish_receipt complete "$out/$publish"
if [[ $family = spans ]]; then
    "$checks" message complete
else
    echo 'Accepted both span caller transfers with their signed callee heap, cursor and byte effects.'
fi
