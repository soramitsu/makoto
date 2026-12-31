#!/bin/sh
# Recheck one linked family against the same image and Core snapshots.
# Print the machine observations only after replaying the generated module.
set -eu
usage() {
    echo 'usage: replay.sh FAMILY IMAGE CORE OUT [BENCHMARK]' >&2
    exit 2
}
case "$#:${1-}" in
    4:copy_proof|4:payload_copy|4:text_object|4:optimized|4:read_prefixes|4:write_prefixes|\
    5:write_prefixes|4:entry_adapter|4:closed_units|4:array_proofs|4:span_calls|\
    4:encoder_calls|4:collection_calls|4:tagged_read) ;;
    *) usage ;;
esac
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/checked-worker.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd -P)
# shellcheck source=../release/literal_tools.sh
. "$native/release/literal_tools.sh"
family=$1
cp -- "$2" "$work/image"
cp -- "$3" "$work/core"
if [ "$#" = 5 ]; then cp -- "$5" "$work/benchmark"; fi
mkdir -p -- "$4"
out=$(CDPATH='' cd -- "$4" && pwd -P)
cd "$work"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
"$reader" ranges image core >./ranges
select_rows() {
    tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    "$tables" select core "$native/$1.json" ranges image
}
# Keep the Unit proofs independent of the Lake library.
theorem_tool() {
    case "$family" in
        entry_adapter|closed_units) "$@" ;;
        *) lake env "$@" ;;
    esac
}
replay() (
    name=$1
    shift
    cd "$formal"
    LEAN_PATH=$out
    case "$family" in
        entry_adapter|closed_units) ;;
        *) LEAN_PATH=$out:$PWD/.lake/build/lib/lean ;;
    esac
    export LEAN_PATH
    for dep in "$@"; do
        theorem_tool lean -DwarningAsError=true -R "$native" -o "$out/$dep.olean" "$native/$dep.lean"
    done
    theorem_tool lean -DwarningAsError=true -R "$out" -o "$out/$name.olean" "$out/$name.lean"
    theorem_tool leanchecker "$name"
) >&2
unpack() {
    head -n 1 packet >counts
    tail -n +2 packet >"$out/$1.lean"
}
case "$family" in
    entry_adapter|closed_units|span_calls|collection_calls|array_proofs)
        worker=${MAKOTO_CHECKED_WORKERS:-$(literal_build checked_workers)} ;;
esac
case "$family" in
    encoder_calls|tagged_read|span_calls|collection_calls|array_proofs)
        calls=${MAKOTO_CHECKED_CALLS:-$(literal_build checked_calls)} ;;
esac
case "$family" in
    text_object|optimized|copy_proof|payload_copy|span_calls)
        "$reader" linkage image >./linkage ;;
esac
case "$family" in
    entry_adapter|closed_units)
        unit=${MAKOTO_UNIT_PROOFS:-$(literal_build unit_proofs)}
        if [ "$family" = entry_adapter ]; then
            echo '["_norito_generated_main"]' >names
            "$reader" code image names >entry-code
            "$reader" export image _norito_generated_main >entry-export
            "$worker" adapter >facts
            "$unit" adapter facts adapter.bin >packet
            unpack LibraryEntry
            replay LibraryEntry EntryAdapter
        else
            "$worker" leaves >facts
            "$unit" leaves facts image >packet
            unpack ClosedUnit
            replay ClosedUnit
        fi ;;
    text_object|optimized)
        object=${MAKOTO_TEXT_OBJECT:-$(literal_build text_object)}
        select_rows text_object/core >selection
        "$reader" index image >image-index
        "$object" bindings image-index image >./bindings
        mode=linked
        if [ "$family" = optimized ]; then mode=optimized; fi
        "$object" "$mode" selection linkage bindings "$native/TextObject.lean.inc" >packet
        unpack TextObjectCandidate
        replay TextObjectCandidate TextCopy TextObject ;;
    copy_proof|payload_copy)
        copy=${MAKOTO_TEXT_COPY:-$(literal_build text_copy)}
        mode=text
        if [ "$family" = payload_copy ]; then
            loop=${MAKOTO_COPY_LOOP:-$(literal_build copy_loop)}
            "$copy" function core >body
            "$loop" body >loop-result
            printf 'ok\n' | cmp -s - loop-result
            mode=payload
        fi
        "$copy" "$mode" core ranges image linkage >packet
        unpack CopyCandidate
        replay CopyCandidate TextCopy ;;
    read_prefixes)
        read_length=${MAKOTO_LENGTH_READ:-$(literal_build length_read)}
        select_rows length_read/core >selection
        "$read_length" --linked selection "$native/LengthRead.lean.inc" >packet
        unpack LengthReadCandidate
        replay LengthReadCandidate ;;
    write_prefixes)
        write_length=${MAKOTO_LENGTH_WRITE:-$(literal_build length_write)}
        fields=${MAKOTO_FIELD_TRACE:-$(literal_build release/field_trace)}
        select_rows length_write/core >selection
        "$fields" widths >./widths
        set -- selection widths "$native/LengthWrite.lean.inc"
        if [ -f benchmark ]; then
            "$reader" index benchmark >benchmark-index
            "$write_length" timed "$@" benchmark-index benchmark >packet
        else
            "$write_length" linked "$@" >packet
        fi
        unpack LengthWriteCandidate
        replay LengthWriteCandidate ;;
    span_calls)
        select_rows checked_calls/span >span
        "$worker" span >put
        "$calls" put-span put >put-count
        "$calls" spans span "$native/SpanCalls.lean.inc" >packet
        head -n 1 packet >span-counts
        "$worker" span-counts >counts
        tail -n +2 packet >"$out/SpanCallCandidate.lean"
        replay SpanCallCandidate TextCopy ;;
    encoder_calls)
        encoder=${MAKOTO_ENCODER_CALLS:-$(literal_build encoder_calls)}
        select_rows checked_calls/encoder >selection
        "$calls" encoders selection >packet
        head -n 1 packet >counts
        tail -n +2 packet >payload
        "$encoder" payload "$native/EncoderCalls.lean.inc" >"$out/EncoderCallsCandidate.lean"
        replay EncoderCallsCandidate ;;
    tagged_read)
        tagged=${MAKOTO_TAGGED_READ:-$(literal_build tagged_read)}
        select_rows checked_calls/tagged >selection
        "$calls" tagged selection >packet
        head -n 1 packet >counts
        tail -n +2 packet >payload
        "$tagged" checked payload "$native/TaggedRead.lean.inc" >"$out/TaggedRead.lean"
        replay TaggedRead ;;
    collection_calls)
        read_length=${MAKOTO_LENGTH_READ:-$(literal_build length_read)}
        select_rows checked_calls/collection >selection
        "$calls" collection selection >packet
        head -n 1 packet >collection-plan
        "$worker" collection
        "$read_length" --dense dense >dense-count
        "$read_length" --wrapper wrapper >wrapper-count
        "$worker" collection-rows >counts
        tail -n +2 packet >"$out/CollectionCases.lean"
        replay CollectionCases Collections ;;
    array_proofs)
        buffers=${MAKOTO_CHECKED_BUFFERS:-$(literal_build checked_buffers)}
        select_rows checked_buffers/array >array
        "$buffers" bind-array array >/dev/null
        "$worker" array
        "$buffers" read_paths read-path >read-rows
        "$buffers" write_paths write-path >write-rows
        "$calls" rows call-path >call-rows
        "$worker" array-rows >counts
        "$buffers" arrays array-paths "$native/Arrays.lean.inc" >"$out/ArrayCandidate.lean"
        replay ArrayCandidate ;;
esac
cat counts
