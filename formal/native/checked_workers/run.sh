#!/bin/sh
# The checked replay owns the input snapshots and publishes one archive.
# Only the remaining symbolic interpreters are called through Python.
set -eu
[ "$#" = 1 ] || { echo 'usage: run.sh JOB' >&2; exit 2; }
job=$(CDPATH='' cd -- "$1" && pwd -P)
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
root=$(CDPATH='' cd -- "$native/../.." && pwd -P)
package=$root/libraries/norito
work=$(mktemp -d "$job/.workers-XXXXXXXX")
flow_pid=
sha_pid=
portable_pid=
timed_pid=
cleanup() {
    for worker_pid in "$flow_pid" "$sha_pid" "$portable_pid" "$timed_pid"; do
        if [ -n "$worker_pid" ]; then wait "$worker_pid" || :; fi
    done
    rm -rf "$work"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
# shellcheck source=../release/literal_tools.sh
. "$native/release/literal_tools.sh"
py=${PYTHON:-python3}
image=$job/candidate.dylib
core=$job/rebuild/library.core.json
artifact=$job/source/norito.core
ofuda=$job/source/norito.ofuda
arg() { jq -er --arg key "$1" '.[$key] // ""' "$job/options"; }
bench=$(arg benchmark-image)
log=$(arg benchmark-log)
frame=$(arg replay-frame)
replay=$(arg replay-core)
a2=$(arg replay-native-a2)
cp "$ofuda" "$work/ofuda"
cp "$job/options" "$work/options"
if [ -n "$bench" ]; then
    cp -- "$bench" "$job/string-benchmark"
    bench=$job/string-benchmark
    if [ -n "$log" ]; then cp -- "$log" "$job/string.log"; fi
fi

# Reuse one locally built checker at all its call sites.
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
MAKOTO_CHECKED_WORKERS=${MAKOTO_CHECKED_WORKERS:-$(literal_build checked_workers)}
MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
MAKOTO_CHECKED_CALLS=${MAKOTO_CHECKED_CALLS:-$(literal_build checked_calls)}
MAKOTO_CHECKED_BUFFERS=${MAKOTO_CHECKED_BUFFERS:-$(literal_build checked_buffers)}
MAKOTO_TEXT_COPY=${MAKOTO_TEXT_COPY:-$(literal_build text_copy)}
MAKOTO_LENGTH_READ=${MAKOTO_LENGTH_READ:-$(literal_build length_read)}
MAKOTO_LENGTH_WRITE=${MAKOTO_LENGTH_WRITE:-$(literal_build length_write)}
MAKOTO_FIELD_TRACE=${MAKOTO_FIELD_TRACE:-$(literal_build release/field_trace)}
MAKOTO_UNIT_PROOFS=${MAKOTO_UNIT_PROOFS:-$(literal_build unit_proofs)}
MACHO_IMAGE=$MAKOTO_IMAGE_READER
export MAKOTO_IMAGE_READER MAKOTO_CHECKED_WORKERS MAKOTO_CORE_TABLES MACHO_IMAGE
export MAKOTO_CHECKED_CALLS MAKOTO_CHECKED_BUFFERS MAKOTO_TEXT_COPY
export MAKOTO_LENGTH_READ MAKOTO_LENGTH_WRITE MAKOTO_FIELD_TRACE MAKOTO_UNIT_PROOFS
ccitt_prepare "$image" "$core"
assemble() ( cd "$work" && "$MAKOTO_CHECKED_WORKERS" "$1" )
linked() {
    family=$1 folder=$2 name=$3
    shift 3
    sh "$native/checked_workers/replay.sh" "$family" "$image" "$core" "$job/$folder" "$@" >"$work/$name"
}
frame_entry() {
    sh "$native/frame_trace.sh" "$image" "$core" --entry "$1" --output "$job/$2" >"$work/$3"
}

sh "$native/flow.sh" --image "$image" --output "$work/flow" --build "$job/flow" >&2 &
flow_pid=$!
if [ -n "$bench" ]; then
    set --
    if [ -n "$frame" ]; then set -- "$frame"; fi
    "$py" -IB "$native/prepared_frame.py" --observe-checked "$bench" "$job/prepared-frame" "$work/timed-frame" \
        "$core" "$job/preflight" "$work/preflight" "$@" >&2 &
    timed_pid=$!
fi
sh "$native/compression/check.sh" "$image" "$core" "$job/sha-compress" >"$work/sha-compress" &
sha_pid=$!
set --
if [ -n "$replay" ]; then set -- --replay "$replay"; fi
(
    cd "$root"
    "$py" -IB "$native/core_verify.py" --core "$core" --object "$image" --output "$job/core-proofs" "$@"
    "$py" -IB "$native/utf8.py" --core "$core" --output "$job/utf8-block"
    sh "$root/formal/lean/audit/check_norito_crc16.sh" --package "$package"
) >"$job/native-checks.log" 2>&1
cp "$job/core-proofs/core-results.json" "$work/scalar"
assemble scalar >"$work/core-arm64"
"$machine" checked "$work/selection" "$work/table" >"$work/crc16"
sh "$native/utf8.sh" "$image" "$core" >"$work/utf8"
linked copy_proof copy text-copy
set --
if [ -n "$a2" ]; then set -- "$a2"; fi
sh "$native/saniwa/native_evidence.sh" scalar "$image" "$artifact" "$ofuda" "$job/saniwa-native" "$@" >"$work/portable" &
portable_pid=$!
linked closed_units closed-unit closed-unit
sh "$native/padding_effects/check.sh" "$image" "$core" "$job/sha-padding" >"$work/sha-padding"
linked text_object text-objects text-object
set --
if [ -n "$bench" ]; then set -- "$bench"; fi
linked write_prefixes length-write length-write "$@"
linked read_prefixes length-read length-read
linked collection_calls collection-calls collection-calls
linked tagged_read tagged-read tagged-read
linked span_calls span-calls span-calls
linked array_proofs arrays arrays
linked encoder_calls encoder-calls encoder-calls
linked payload_copy payload-copy payload-copy

MAKOTO_INITIAL_EFFECTS=${MAKOTO_INITIAL_EFFECTS:-$(literal_build initial_effects)}
MAKOTO_SHA_WRAPPERS=${MAKOTO_SHA_WRAPPERS:-$(literal_build sha_wrappers)}
export MAKOTO_INITIAL_EFFECTS MAKOTO_SHA_WRAPPERS
sh "$native/initial_effects/check.sh" "$image" "$core" "$job/sha-initial" >"$work/sha-initial"
wait "$sha_pid"
sha_pid=
sh "$native/update_effects/check.sh" "$image" "$core" "$job/sha-update" >"$work/sha-update"
sh "$native/sha_wrappers/check.sh" "$image" "$core" "$job/sha-final" >"$work/sha-final"
sh "$native/sha_wrappers/check.sh" --digest "$image" "$core" "$job/sha-digest" >"$work/sha-digest"
assemble sha >"$work/available"
sh "$native/sha_wrappers/check.sh" --tests "$image" "$core" "$work/available" "$job/sha-tests" >"$work/sha-tests"
wait "$flow_pid"
flow_pid=

MAKOTO_CRC64_MACHINE=${MAKOTO_CRC64_MACHINE:-$(literal_build crc64_machine)}
MAKOTO_FRAME_TRACE=${MAKOTO_FRAME_TRACE:-$(literal_build frame_trace)}
MAKOTO_FRAME_OBLIGATIONS=${MAKOTO_FRAME_OBLIGATIONS:-$(literal_build frame_obligations)}
export MAKOTO_CRC64_MACHINE MAKOTO_FRAME_TRACE MAKOTO_FRAME_OBLIGATIONS
sh "$native/crc64_edges.sh" --image "$image" --symbol _mk_crc64_xz_copy --receipt "$work/blocks" --mutations >&2
echo '["_mk_crc64_xz_copy"]' >"$work/keys"
"$MAKOTO_IMAGE_READER" code "$image" "$work/keys" >"$work/helper"
"$MAKOTO_CORE_TABLES" select "$core" "$native/crc64_machine/wrapper.json" "$work/ranges" "$image" >"$work/wrapper"
"$MAKOTO_CRC64_MACHINE" wrapper "$core" "$work/wrapper" "$work/helper" "$image" "$work/blocks" >"$work/crc64"
frame_entry write_header header-write header-write
frame_entry seal_frame frame-write/seal_frame seal_frame
frame_entry write_frame frame-write/write_frame write_frame
sh "$release/fields.sh" --checked "$image" "$core" "$job/field-marks" >"$work/field-marks"
bounded=$(assemble reader)
if [ "$bounded" = false ]; then frame_entry inspect_header frame-read/inspect_header inspect_header; fi
frame_entry open_frame frame-read/open_frame open_frame
assemble closed >"$work/loans"
"$py" -IB "$native/core_closed.py" --observe-checked "$image" "$core" "$job/closed-core" "$work/loans" "$work/closed-core" >&2
sh "$native/crc64_contract.sh" --package "$package" >"$work/correspondence"
if [ -n "$bench" ]; then
    sh "$native/crc64_edges.sh" --image "$bench" --symbol _mk_crc64_update --receipt "$work/timed-crc" --mutations >&2
    wait "$timed_pid"
    timed_pid=
    if [ -n "$log" ]; then sh "$native/benchmark_result.sh" "$bench" "$job/string.log" >"$work/timings"; fi
fi
assemble frames >"$work/summary"
"$MAKOTO_UNIT_PROOFS" frame "$work/summary" >"$work/plan"
sh "$native/frame_closed.sh" "$image" "$core" --output "$job/frame-closed" >"$work/frame-closed"
MAKOTO_LITERAL_MACHINE=${MAKOTO_LITERAL_MACHINE:-$(literal_build release/literal_machine)}
export MAKOTO_LITERAL_MACHINE
for leaf in parse format; do
    sh "$native/literal_io.sh" "$image" "$core" --entry "$leaf" --output "$job/literal-io/$leaf" >"$work/$leaf"
done
sh "$native/literal_io.sh" "$image" "$core" --entry cache --output "$job/literal-cache" >"$work/literal-cache"
assemble fixtures >"$work/groups"
"$py" -IB "$native/package_closed.py" --observe-checked "$image" "$core" "$job" "$work/groups" "$work/package-closed" >&2
linked entry_adapter entry-adapter entry-adapter
wait "$portable_pid"
portable_pid=
sh "$native/faults/verify.sh" --image "$image" --core "$artifact" --ofuda "$ofuda" --out "$work/faults" >&2
cp "$work/faults/diagnostics.json" "$work/diagnostics"
archive=$(jq -er '.proof_directory | select(test("^proofs-[a-zA-Z0-9]+$"))' "$work/diagnostics")
# Replace the standalone archive locator with the checked receipt after assembly.
cmp "$work/diagnostics" "$work/faults/$archive/diagnostics.json"
mv "$work/faults/$archive/diagnostics.json" "$work/standalone"
mv "$work/faults/$archive" "$job/diagnostics"
assemble finish >"$work/observations"
mv "$work/observations" "$job/observations"
