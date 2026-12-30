#!/usr/bin/env bash
# Replay a signed validator and span-writer pair before publishing any
# linked string, reader or tagged theorem.
set -euo pipefail
export LC_ALL=C
native=$(cd "$(dirname "$0")/.." && pwd -P)
usage() {
    echo 'usage: bash string_results.sh [--readers | --lengths | --tagged STRINGS] VALIDATOR SPAN OUTPUT'
    echo '       bash string_results.sh --utf8-callers VALIDATOR_DIRECTORY OUTPUT'
}
mode="strings"
case ${1:-} in
    -h|--help) usage; exit 0 ;;
    --readers) mode=spans; shift ;;
    --lengths) mode=lengths; shift ;;
    --tagged) [[ $# -ge 2 ]] || { usage >&2; exit 2; }
              mode=tagged; string_inputs=$2; shift 2 ;;
    --utf8-callers) shift; exec sh "$native/release/utf8_callers.sh" "$@" ;;
esac
[[ $# = 3 && -n $1 && -n $2 && -n $3 && $1 != -* ]] || { usage >&2; exit 2; }
proof_inputs=$1
span_inputs=$2
mkdir -p -- "$3"
out=$(cd "$3" && pwd -P)
work=$(mktemp -d "$out/.string-proof.XXXXXXXX")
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
tagged=${MAKOTO_TAGGED_PATHS:-$(literal_build release/tagged_paths)}
MAKOTO_MODULE_IDENTITY=${MAKOTO_MODULE_IDENTITY:-$(literal_build release/module_identity)}
export MAKOTO_MODULE_IDENTITY

archive "$proof_inputs" public
validator=$record_dir
archive "$span_inputs" span
writer=$record_dir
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

stage=$(mktemp -d "$out/proofs-XXXXXXXX")
lib=$formal/.lake/build/lib/lean
compile() {
    local folder=$1 name=$2
    local IFS=:
    if [[ $# = 3 ]]; then cp "$3" "$folder/$name.lean"; fi
    sh "$release/guard_observer/compile.sh" "$folder/$name.lean" "$folder" "${search[*]}"
}

check_inputs() {
    archive_compare "$work/public" "$validator"
    archive_compare "$work/span" "$writer"
}

compile_fixed() (
    local dir=$1 solver
    local IFS=:
    cd "$formal"
    solver=$(lake env which cadical)
    export MAKOTO_CORE_LRAT_DIR="$dir" MAKOTO_CORE_CADICAL="$solver" LEAN_PATH="$dir:${search[*]}"
    unset MAKOTO_CORE_REPLAY_DIR
    lean "-Dsat.solver=$native/core_lrat.sh" -DwarningAsError=true -R "$dir" \
        -o "$dir/PrefixImage.olean" "$dir/PrefixImage.lean" >"$dir/PrefixImage.log" 2>&1 ||
        { cat "$dir/PrefixImage.log" >&2; exit 1; }
    leanchecker PrefixImage
    literal_rup "$dir"
)

strings_proof() {
    local dir=$1 pair
    local fixed=$1/fixed
    mkdir -p "$fixed"
    search=("$dir" "$fixed" "$writer" "$validator" "$validator/full-word" "$lib" "$validator/block" "$validator/block/words")
    cmp "$lib/audit/Norito/Utf8Machine.olean" "$validator/block/audit/Norito/Utf8Machine.olean"
    prefix=${MAKOTO_PREFIX_PATHS:-$(literal_build release/prefix_paths)}
    "$suite" bind "$work" "$validator" "$writer" >"$work/prefix"
    "$prefix" signed "$work/prefix" "$native/core_axioms.lean.inc" >"$work/lifted"
    jq -c '.[2]' "$work/lifted" >"$work/offsets"
    "$prefix" flow "$work/prefix" "$work/offsets" "$release/prefix_flow.lean.inc" >"$work/flow"
    "$prefix" controls "$work/prefix" "$work/offsets" "$release/prefix_flow.lean.inc" >"$work/controls"
    "$tagged" linked-utf8 "$work/ids" "$work/ranges" "$work/image" "$release/utf8_callers.lean.inc" \
        "$release/tagged_paths/string_edits.json" >"$work/callers"
    literal_rup "$validator/full-word"
    literal_rup "$validator/block/words"
    check_inputs
    jq -erj '.[0]' "$work/lifted" >"$fixed/PrefixImage.lean"
    compile_fixed "$fixed"
    jq -erj '.[0]' "$work/flow" >"$dir/PrefixFlow.lean"
    compile "$dir" PrefixFlow
    jq -erj '.[0]' "$work/callers" >"$dir/Utf8Callers.lean"
    compile "$dir" Utf8Callers
    "$signed" strings "$work/program" >"$dir/StringSigned.lean"
    compile "$dir" StringSigned
    compile "$dir" PrefixResult "$release/prefix_result.lean.inc"
    "$suite" action "$work/lifted" >"$dir/PrefixAction.lean"
    compile "$dir" PrefixAction
    for pair in PrefixSource:prefix_source PrefixContract:prefix_contract PrefixNative:prefix_native \
                PrefixPhysical:prefix_physical PrefixString:prefix_string_result \
                StringWriter:string_writer_verified StringResults:string_results; do
        compile "$dir" "${pair%:*}" "$release/${pair#*:}.lean.inc"
    done
    check_inputs
    archive_objects "$dir"
    archive_stale "$dir"
    "$suite" strings "$work" "$dir" >"$dir/string-results.json"
}

tagged_proof() {
    local pair strings
    archive "$string_inputs" strings
    strings=$record_dir
    search=("$stage" "$strings" "$strings/fixed" "$writer" "$validator" "$validator/full-word" "$lib" \
            "$validator/block" "$validator/block/words")
    "$suite" bind "$work" "$validator" "$writer" "$strings" >"$work/linked-prefix"
    "$tagged" change-tagged "$work/program" >"$work/changed"
    "$signed" tagged "$work/changed" >"$work/alternate"
    "$tagged" linked-tagged "$work/ids" "$work/ranges" "$work/image" "$release/tagged_rows.lean.inc" \
        "$release/tagged_paths/control.lean.inc" "$work/alternate" >"$work/packet"
    literal_rup "$strings/fixed"
    check_inputs
    archive_compare "$work/strings" "$strings"
    "$signed" tagged "$work/program" >"$stage/TaggedSigned.lean"
    compile "$stage" TaggedSigned
    jq -erj '.[0]' "$work/packet" >"$stage/TaggedRows.lean"
    compile "$stage" TaggedRows
    for pair in TaggedReader:tagged_reader TaggedWriter:tagged_writer \
                TaggedReadBytes:tagged_read_bytes TaggedWriteBytes:tagged_write_bytes; do
        compile "$stage" "${pair%:*}" "$release/${pair#*:}.lean.inc"
    done
    jq -erj '.[1]' "$work/packet" >"$stage/TaggedControl.lean"
    compile "$stage" TaggedControl
    compile "$stage" TaggedAudit "$release/tagged_paths/audit.lean.inc"
    check_inputs
    archive_compare "$work/strings" "$strings"
    archive_objects "$stage"
    archive_stale "$stage"
    cmp "$work/strings" "$string_inputs"
    "$suite" tagged "$work" "$stage" >"$stage/tagged-results.json"
}

readers_proof() {
    local paths package nested=$stage/strings name
    package=$release/reader_paths
    paths=${MAKOTO_READER_PATHS:-$(literal_build release/reader_paths)}
    strings_proof "$nested"
    search=("$stage" "$nested" "$nested/fixed" "$writer" "$validator" "$validator/full-word" "$lib" \
            "$validator/block" "$validator/block/words")
    "$paths" prefix "$nested/string-results.json" "$work/image" >/dev/null
    "$signed" "$mode" "$work/program" >"$work/signed"
    if [[ $mode = lengths ]]; then
        archive_compare "$nested/string-results.json" "$nested"
        for name in length count; do
            "$paths" "change-$name" "$work/program" "$work/ids" >"$work/changed"
            "$signed" lengths "$work/changed" >"$work/$name"
        done
        jq -nc --rawfile template "$release/length_readers.lean.inc" \
            --rawfile source "$package/source.lean.inc" --rawfile difference "$package/difference.lean.inc" \
            --rawfile length "$work/length" --rawfile count "$work/count" \
            '{template:$template,source:$source,difference:$difference,length:$length,count:$count}' >"$work/templates"
        set -- LengthSigned LengthReaders LengthControls
    else
        "$paths" change-spans "$work/program" "$work/ids" >"$work/changed"
        "$signed" spans "$work/changed" >"$work/alternate"
        jq -nc --rawfile template "$release/span_reader_result.lean.inc" \
            --rawfile control "$package/span_control.lean.inc" --slurpfile edits "$package/edits.json" \
            --rawfile alternate "$work/alternate" \
            '{template:$template,control:$control,edits:$edits[0],alternate:$alternate}' >"$work/templates"
        set -- SpanReadSigned SpanRead SpanReadControls
    fi
    "$paths" "linked-$mode" "$work/ids" "$work/ranges" "$work/image" "$work/templates" >"$work/packet"
    compile "$stage" "$1" "$work/signed"
    jq -erj '.[0][0]' "$work/packet" >"$stage/$2.lean"
    compile "$stage" "$2"
    jq -erj '.[0][1]' "$work/packet" >"$stage/$3.lean"
    compile "$stage" "$3"
    if [[ $mode = lengths ]]; then
        archive_compare "$nested/string-results.json" "$nested"
        check_inputs
    fi
    archive_objects "$stage"
    if [[ $mode = lengths ]]; then archive_stale "$stage"; fi
    "$suite" "$mode" "$work" "$stage" >"$stage/$result"
}

case $mode in
    strings) result=string-results.json; strings_proof "$stage" ;;
    tagged) result="tagged-results.json"; tagged_proof ;;
    lengths) result=length-readers.json; readers_proof ;;
    spans) result=span-readers.json; readers_proof ;;
esac
cmp "$work/public" "$proof_inputs"
cmp "$work/span" "$span_inputs"
for name in image core ofuda artifact source-replay.jsonl definitions; do
    cmp "$inputs/$name" "$work/$name"
done
cp "$stage/$result" "$work/report"
mv "$work/report" "$out/$result"
stage=
case $mode in
    strings) echo 'Verified signed payload string results for read_string, write_string, get_prefix' ;;
    tagged) jq -r '[.entries|length,([.[]|.instruction_words]|add)] as $sizes |
        [ $sizes[], (.native_mutations|length) ] | map(tostring) | join(" ")' "$out/$result" ;;
    lengths) echo "Verified length and count readers with $(jq -r '.native_mutations|length' "$out/$result") machine controls" ;;
    spans) echo 'Verified signed get_span, read_field and read_bytes' ;;
esac
