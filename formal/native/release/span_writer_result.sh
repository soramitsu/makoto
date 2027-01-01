#!/usr/bin/env bash
# Replay the signed byte-slice callee before elaborating its callers.
set -euo pipefail
export LC_ALL=C
native=$(cd "$(dirname "$0")/.." && pwd -P)
usage() {
    echo 'usage: bash span_writer_result.sh [--text] VALIDATOR OUTPUT'
    echo '       bash span_writer_result.sh --callers VALIDATOR SPAN OUTPUT'
    echo '       bash span_writer_result.sh --encoder [--string] VALIDATOR SPAN CALLERS OUTPUT'
}
invalid() { usage >&2; exit 2; }
mode=span
case ${1:-} in
    -h|--help) usage; exit 0 ;;
    --text) mode=text; shift ;;
    --callers) mode=caller; shift ;;
    --encoder) mode=encoder; shift
        if [[ ${1:-} = --string ]]; then mode=string; shift; fi ;;
    --callee) mode=callee; shift ;;
    -*) invalid ;;
esac
case $mode in
    span|text|callee) [[ $# = 2 ]] || invalid ;;
    caller) [[ $# = 3 ]] || invalid ;;
    encoder|string) [[ $# = 4 ]] || invalid ;;
esac
for argument in "$@"; do [[ -n $argument && $argument != -* ]] || invalid; done
output=${!#}
mkdir -p -- "$output"
out=$(cd "$output" && pwd -P)
work=$(mktemp -d "$out/.writer.XXXXXXXX")
stage=
cleanup() {
    rm -rf "$work"
    if [[ -n $stage ]]; then rm -rf "$stage"; fi
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
formal=$(cd "$formal" && pwd -P)
# shellcheck source=formal/native/release/string_evidence/objects.sh
. "$release/string_evidence/objects.sh"
mkdir "$work/cache"
suite=${MAKOTO_STRING_EVIDENCE:-$(literal_build release/string_evidence)}
tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
calls=${MAKOTO_CHECKED_CALLS:-$(literal_build checked_calls)}
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
revision=${MAKOTO_REVISION:-$(literal_build release/revision)}
signed=${MAKOTO_SIGNED:-$(literal_build release/signed)}
MAKOTO_MODULE_IDENTITY=${MAKOTO_MODULE_IDENTITY:-$(literal_build release/module_identity)}
export MAKOTO_MODULE_IDENTITY
lib=$formal/.lake/build/lib/lean
if [[ $mode = encoder || $mode = string ]]; then
    archive "$1" public
else
    archive "$1" public utf8-result.json
fi
validator=$record_dir
if [[ $mode = caller || $mode = encoder || $mode = string ]]; then
    if [[ $mode = caller ]]; then
        archive "$2" span span-writer.json
    else
        archive "$2" span
    fi
    writer=$record_dir
fi
if [[ $mode = encoder || $mode = string ]]; then
    archive "$3" wrappers
    wrappers=$record_dir
    if [[ $mode = string ]]; then
        # The three cross-referenced receipts commit to their exact bytes.
        cmp "$work/public" "$validator/$(basename "$1")"
        cmp "$work/span" "$writer/$(basename "$2")"
        cmp "$work/wrappers" "$wrappers/$(basename "$3")"
    fi
fi
inputs=$validator/inputs
for name in image core ofuda artifact source-replay.jsonl definitions; do
    cp "$inputs/$name" "$work/$name"
done
"$tables" source "$work/core" "$work/artifact" "$work/ofuda" "$work/source-replay.jsonl" >"$work/source-id"
"$suite" canonical "$work/core" >"$work/program"
"$suite" canonical "$work/artifact" >"$work/canonical"
"$tables" compare "$work/program" "$work/canonical" >"$work/transfer"
"$reader" linked "$work/image" "$work/core" "$work/image" "$work/artifact" >"$work/links"
"$revision" binding "$work/source-id" "$work/links" "$work/transfer" >"$work/source"
"$reader" ranges "$work/image" "$work/program" >"$work/ranges"
"$tables" select "$work/program" "$native/checked_calls/span.json" >"$work/selection"
"$calls" bind "$work/selection" >"$work/ids"
"$suite" writer-bind "$work" "$validator" >/dev/null

if [[ $mode = callee ]]; then
    # Saniwa checks the transferred archive at the exact relative path callee.
    mkdir "$out/callee"
    stage=$out/callee
else
    stage=$(mktemp -d "$out/proofs-XXXXXXXX")
fi

compile() {
    local dir=$1 module=$2
    local IFS=:
    if [[ $# = 3 ]]; then cp "$3" "$dir/$module.lean"; fi
    sh "$release/guard_observer/compile.sh" "$dir/$module.lean" "$dir" "${search[*]}"
}

changed() {
    "$suite" writer-post "$work" "$1" >"$work/condition"
    "$paths" changed "$work/condition" >"$work/changed-post"
    "$suite" writer-patch "$work" "$1" >"$work/changed"
    "$signed" "$2" "$work/changed" >"$work/$3"
}

writer_sources() {
    local dir=$1 kind=$2 entry=$3 clause=$4 proof=$5 control=$6
    cp "$release/$7.lean.inc" "$work/positive"
    cp "$release/span_paths/${kind}_control.lean.inc" "$work/negative"
    "$signed" "$clause" "$work/program" >"$work/post"
    changed "$entry" "$clause" changed-clause
    if [[ $kind = caller ]]; then
        "$signed" write_bytes "$work/program" >"$work/other"
        changed write_bytes write_bytes other-changed
    fi
    "$suite" writer-source "$work" "$kind" >"$dir/$proof.lean"
    "$suite" writer-control "$work" "$kind" >"$dir/$control.lean"
    compile "$dir" "$proof"
    compile "$dir" "$control"
}

span_proof() {
    local dir=$1
    search=("$dir" "$validator" "$validator/full-word" "$lib" "$validator/block" "$validator/block/words")
    cmp "$lib/audit/Norito/Utf8Machine.olean" "$validator/block/audit/Norito/Utf8Machine.olean"
    archive_compare "$work/public" "$validator"
    lengths=${MAKOTO_LENGTH_WRITE:-$(literal_build length_write)}
    "$tables" select "$work/program" "$native/length_write/core.json" >"$work/length-inputs"
    "$lengths" bind "$work/length-inputs" >/dev/null
    "$reader" linkage "$work/image" >"$work/linkage"
    cp "$release/span_paths/edits.json" "$work/tests"
    cp "$release/span_paths/rows.lean.inc" "$work/span-rows"
    cp "$release/span_paths/path.lean.inc" "$work/path"
    cp "$native/LengthWrite.lean.inc" "$work/length"
    "$suite" writer-input "$work" span >"$work/request"
    "$paths" span "$work/request" >"$work/lifted"
    jq -jer '.[2][0]' "$work/lifted" >"$dir/SpanRows.lean"
    jq -jer '.[2][1]' "$work/lifted" >"$dir/SpanPath.lean"
    compile "$dir" NoritoRadix "$native/../lean/audit/NativeProof/NoritoRadix.lean.inc"
    compile "$dir" SpanPrefixSource "$release/span_prefix_source.lean.inc"
    compile "$dir" SpanHeap "$release/span_heap.lean.inc"
    compile "$dir" SpanRows
    compile "$dir" SpanPath
    writer_sources "$dir" span put_span span-write SpanWriter SpanWriterControl span_writer_result
    archive_compare "$work/public" "$validator"
    archive_objects "$dir"
    archive_stale "$dir"
    "$suite" span-writer "$work" "$dir" >"$dir/span-writer.json"
}

caller_proof() {
    metadata=${MAKOTO_WRITER_SOURCE:-$(literal_build release/writer_source)}
    jq -cS --slurpfile nested "$stage/span/span-writer.json" \
        '{string:false,span:.,nested:$nested[0]}' "$work/span" >"$work/archive"
    "$metadata" archive "$work/archive" >/dev/null
    search=("$writer" "$stage" "${search[@]}")
    archive_compare "$work/span" "$writer"
    search=("$stage" "$stage/span" "$validator" "$validator/full-word" "$lib" "$validator/block" "$validator/block/words")
    "$suite" writer-input "$work" caller >"$work/request"
    "$paths" callers "$work/request" >"$work/lifted"
    writer_sources "$stage" caller write_field write_field SpanCaller SpanCallerControl span_caller_result
    archive_objects "$stage"
    "$suite" span-callers "$work" "$stage" >"$stage/span-callers.json"
}

# The independent register interpreter executes both settings of the
# encoder flag. Compare every even row and require every changed image
# to fail in the interpreter before using its diagnostic.
text_reference() {
    local machine count i
    machine=${MAKOTO_ENCODER_CALLS:-$(literal_build encoder_calls)}
    "$suite" text-reference "$work" original >"$work/routine"
    "$machine" "$work/routine" >"$work/reference"
    : >"$work/reasons"
    count=$(jq -er '.controls|length' "$work/write_text")
    for ((i=0; i<count; i++)); do
        "$suite" text-reference "$work" "$i" >"$work/routine"
        if "$machine" "$work/routine" >"$work/unexpected" 2>"$work/error"; then
            echo 'independent interpreter accepted a changed Text encoder' >&2
            exit 1
        else
            [[ $? = 1 && ! -s $work/unexpected && -s $work/error ]] || return 1
        fi
        cat "$work/error" >>"$work/reasons"
    done
}

encoder_modules() {
    local kind=$1 module=$2 name trace
    shift 2
    trace=${MAKOTO_WRITER_TRACE:-$(literal_build release/writer_trace)}
    cp "$release/writer_trace/controls.json" "$work/controls"
    for name in "$@"; do
        "$suite" encoder-trace "$work" "$name" >"$work/trace"
        "$trace" "$work/trace" >"$work/$name"
    done
    if [[ $kind = text ]]; then text_reference; fi
    if [[ $kind = span ]]; then cp "$release/encoder_span_machine.lean.inc" "$work/machine"; fi
    cp "$release/encoder_${kind}_result.lean.inc" "$work/template"
    cp "$release/writer_source/${kind}_control.lean.inc" "$work/control-template"
    "$suite" encoder-select "$work" "$kind" >"$work/request"
    "$metadata" select "$work/request" >"$work/jobs"
    "$suite" encoder-modules "$work" "$kind" >"$work/request"
    "$metadata" modules "$work/request" >"$work/modules"
    jq -jer '.[0]' "$work/modules" >"$work/theorem"
    jq -jer '.[1]' "$work/modules" >"$work/control"
    compile "$stage" "$module" "$work/theorem"
    compile "$stage" "${module}Control" "$work/control"
    "$suite" encoder-summary "$work" "$kind" >"$work/request"
    "$metadata" "report-$kind" "$work/request" >"$work/encoder"
}

text_proof() {
    metadata=${MAKOTO_WRITER_SOURCE:-$(literal_build release/writer_source)}
    cp "$release/text_writer_rows.lean.inc" "$work/text-rows"
    "$suite" writer-input "$work" text >"$work/request"
    "$paths" text "$work/request" >"$work/lifted"
    search=("$stage" "${search[@]}")
    jq -jer '.[2]' "$work/lifted" >"$stage/TextRows.lean"
    compile "$stage" TextRows
    archive_compare "$stage/span/span-writer.json" "$stage/span"
    writer_sources "$stage" text write text-write TextWriter TextWriteControl text_writer_result
    encoder_modules text EncoderText write_text
    archive_compare "$stage/span/span-writer.json" "$stage/span"
    archive_compare "$work/public" "$validator"
    archive_objects "$stage"
    archive_stale "$stage"
    "$suite" text-writer "$work" "$stage" >"$stage/text-writer.json"
}

compare_encoder() {
    archive_compare "$work/public" "$validator"
    archive_compare "$work/span" "$writer"
    archive_compare "$work/wrappers" "$wrappers"
}

encoder_proof() {
    local kind=$1 dir
    metadata=${MAKOTO_WRITER_SOURCE:-$(literal_build release/writer_source)}
    if [[ $kind = string ]]; then
        dir=fixed
    else
        jq -cS --slurpfile nested "$wrappers/span/span-writer.json" \
            '{string:false,span:.,nested:$nested[0]}' "$work/span" >"$work/archive"
        "$metadata" archive "$work/archive" >/dev/null
        dir=span
    fi
    "$suite" encoder-inputs "$work" "$kind" >"$work/dependencies"
    "$metadata" dependencies "$work/dependencies" >"$work/base"
    search=("$stage" "$wrappers" "$wrappers/$dir" "$writer" "$validator" "$validator/full-word" \
        "$lib" "$validator/block" "$validator/block/words")
    compare_encoder
    if [[ $kind = string ]]; then
        encoder_modules string EncoderString write_string
    else
        encoder_modules span EncoderSpan write_field write_bytes
    fi
    compare_encoder
    archive_objects "$stage"
    archive_stale "$stage"
    "$suite" encoder "$work" "$stage" >"$stage/$result"
}

case $mode in
    span|callee|text|caller)
        paths=${MAKOTO_SPAN_PATHS:-$(literal_build release/span_paths)}
        if [[ $mode = span || $mode = callee ]]; then
            result=span-writer.json
            span_proof "$stage"
        else
            mkdir "$stage/span"
            span_proof "$stage/span"
            if [[ $mode = text ]]; then
                result=text-writer.json
                text_proof
            else
                result=span-callers.json
                caller_proof
            fi
        fi ;;
    encoder) result=encoder-spans.json; encoder_proof span ;;
    string) result=encoder-string.json; encoder_proof string ;;
esac
cmp "$work/public" "$1"
if [[ $# -ge 3 ]]; then cmp "$work/span" "$2"; fi
if [[ $# = 4 ]]; then cmp "$work/wrappers" "$3"; fi
for name in image core ofuda artifact source-replay.jsonl definitions; do
    cmp "$inputs/$name" "$work/$name"
done
if [[ $mode = callee ]]; then stage=; exit 0; fi
cp "$stage/$result" "$work/report"
mv "$work/report" "$out/$result"
stage=
case $mode in
    span) jq -r '[.entry, .prefix_cases, .typed_path_instruction_words] | join(" ")' "$out/$result" ;;
    caller) echo 'Replayed signed write_field and write_bytes on all three layouts' ;;
    text) jq -r '[.entry,.reached_instruction_words,(.mutation_controls|length)],
        [.encoder.entry,.encoder.machine_words,(.encoder.mutation_controls|length)] | join(" ")' "$out/$result" ;;
    encoder) echo 'Replayed encoder::write_field and encoder::write_bytes' ;;
    string) jq -r '[.entry,.machine_words,.discriminant_cases,(.compiled_modules|length)] | join(" ")' "$out/$result" ;;
esac
