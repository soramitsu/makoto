#!/usr/bin/env bash
# Replay the signed UTF-8 validators, their packed word proof, the private
# scanner or the Text assignment. Each run binds the archived source replay,
# canonical Core and linked image before compiling the regenerated modules.
# `sh` may be bash in POSIX mode, which refuses process substitution.
case "${BASH_VERSION:-}:${SHELLOPTS:-}:" in
    :*|*:posix:*) exec bash "$0" "$@" ;;
esac
set -euo pipefail
export LC_ALL=C
native=$(cd "$(dirname "$0")/.." && pwd -P)
usage() {
    echo 'usage: utf8_result.sh [--block] INPUTS OUTPUT'
    echo '       utf8_result.sh --assign UTF8_RESULT_JSON OUTPUT'
    echo '       utf8_result.sh --words PUBLIC_PROOF_DIRECTORY OUTPUT'
}
bad() { usage >&2; exit 2; }
mode=public
args=()
while [[ $# -gt 0 ]]; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --block|--assign|--words)
            [[ $mode = public || $mode = "${1#--}" ]] || bad
            mode=${1#--} ;;
        --) shift; args+=("$@"); break ;;
        -*) bad ;;
        *) args+=("$1") ;;
    esac
    shift
done
[[ ${#args[@]} = 2 && -n ${args[0]} && -n ${args[1]} ]] || bad
work=$(mktemp -d "${TMPDIR:-/tmp}/utf8-result.XXXXXXXX")
# Bash 3.2, the macOS sh, leaves an unset variable or a syntax error with
# status 0 once an EXIT trap is set. Every run that stops early has status 1.
finished=
trap 'rm -rf "$work"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
formal=$(cd "$formal" && pwd -P)
# shellcheck source=formal/native/release/string_evidence/objects.sh
. "$release/string_evidence/objects.sh"
mkdir "$work/cache"
mkdir -p -- "${args[1]}"
out=$(cd -- "${args[1]}" && pwd -P)
lib=$formal/.lake/build/lib/lean
paths=${MAKOTO_UTF8_PATHS:-$(literal_build release/utf8_paths)}
suite=${MAKOTO_STRING_EVIDENCE:-$(literal_build release/string_evidence)}
writer=${MAKOTO_CHECKED_REPLAY:-$(literal_build checked_replay)}
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
MAKOTO_UTF8_MACHINE=${MAKOTO_UTF8_MACHINE:-$(literal_build utf8_machine)}
MAKOTO_FRAME_OBLIGATIONS=${MAKOTO_FRAME_OBLIGATIONS:-$(literal_build frame_obligations)}
MAKOTO_RUP_CHECK=${MAKOTO_RUP_CHECK:-$(literal_build rup_check)}
export MAKOTO_IMAGE_READER MAKOTO_CORE_TABLES MAKOTO_UTF8_MACHINE MAKOTO_FRAME_OBLIGATIONS MAKOTO_RUP_CHECK
reader=$MAKOTO_IMAGE_READER
tables=$MAKOTO_CORE_TABLES
machine=$MAKOTO_UTF8_MACHINE
if [[ $mode = public || $mode = assign ]]; then
    MAKOTO_MODULE_IDENTITY=${MAKOTO_MODULE_IDENTITY:-$(literal_build release/module_identity)}
    export MAKOTO_MODULE_IDENTITY
fi

# step FILE COMMAND...: a checker that prints nothing has failed, whatever
# its status. An empty file would later be read as null.
step() {
    local file=$1
    shift
    "$@" >"$file" || return $?
    [[ -s $file ]] || { echo 'empty checker result' >&2; return 1; }
}
# agreed MODE FILE: the shared archive functions read only the status of a
# module comparison. Its report is never empty either.
agreed() { step "$work/agreed" "$MAKOTO_MODULE_IDENTITY" "$1" "$work/$2"; }
# This script needs process substitution, so it cannot use POSIX mode. A
# step inside a command substitution then has to return its own failure.
digest() {
    local folder
    folder=$(dirname "$1") || return 1
    printf '%s\n' "${1##*/}" >"$work/name" || return 1
    (cd "$folder" && "$audit" hashes "$work/name") | jq -er '.[]'
}
publish() {
    jq -cS . "$1" >"$work/sorted"
    step "$work/pretty" "$writer" pretty "$work/sorted"
    cp "$work/pretty" "$2/.utf8-$$"
    mv "$2/.utf8-$$" "$2/$3"
}
compile() {
    local folder=$1 name=$2
    local IFS=:
    sh "$release/guard_observer/compile.sh" "$folder/$name.lean" "$folder" "${search[*]}"
}
# The definitions and machine model carry their own compiler options.
definition() (
    local folder=$1 source=$2 module=$3
    local IFS=:
    shift 3
    cd "$formal"
    export LEAN_PATH="${search[*]}"
    lean "$@" -DwarningAsError=true -R "$folder" -o "${source%.lean}.olean" "$source"
    leanchecker "$module"
)
bind_source() {
    local revision
    revision=${MAKOTO_REVISION:-$(literal_build release/revision)}
    step "$work/source-id" "$tables" source "$1/core" "$1/artifact" "$1/ofuda" "$1/source-replay.jsonl"
    step "$work/program" "$suite" canonical "$1/core"
    step "$work/canonical" "$suite" canonical "$1/artifact"
    step "$work/transfer" "$tables" compare "$work/program" "$work/canonical"
    step "$work/links" "$reader" linked "$1/image" "$1/core" "$1/image" "$1/artifact"
    step "$work/signed" "$revision" binding "$work/source-id" "$work/links" "$work/transfer"
}
# Read one linked function from the image and its table entry.
entry() {
    local fid pc offset size
    fid=$(jq -er --arg module "${1%::*}" --arg name "${1##*::}" \
        '[.fns|to_entries[]|select(.value.name=={module:$module,name:$name}).key]
         |if length==1 then .[0] else error("ambiguous or missing function") end' "$work/program")
    read -r fid pc offset size < <(jq -er --argjson id "$fid" '.[]|select(.[0]==$id)|@tsv' "$work/ranges")
    # The other order could end tail with a broken pipe.
    head -c "$((offset+size))" "$2" | tail -c "$size" >"$work/$3"
    printf '%s %s\n' "$fid" "$pc" >"$work/$3.entry"
}
code_words() { od -An -v -t u4 "$1" | jq -cs .; }
sources() (
    cd "$native"
    local package
    printf '%s\n' "$@" >"$work/files"
    for package in release/utf8_paths utf8_machine image core_tables release/module_identity; do
        echo "$package/Kamotsu.toml"
        find "$package/src" -name '*.mkt' -type f
    done >>"$work/files"
    step "$work/digests" "$audit" hashes "$work/files"
    cat "$work/digests"
)

# Verify the packed word equation, then replace each mask in the exact
# signed definition and require its counterexample to compile.
verify_blocks() {
    local inputs=$1 dir=$2 part=$2/words
    local search
    bind_source "$inputs"
    cp "$work/signed" "$work/block-source"
    step "$work/block-controls" "$paths" block "$inputs/definitions" "$inputs/ofuda"
    mkdir -p "$part" "$dir/MakotoPkg"
    printf '{"module":"Utf8BlockWords","theorem":"Norito.Release.Utf8BlockSource.packedLanes"}' >"$work/obligation"
    step "$work/module" "$MAKOTO_FRAME_OBLIGATIONS" scoped "$work/obligation" "$release/utf8_block_source_words.lean.inc" \
        "$native/core_axioms.lean.inc"
    case $(head -n 1 "$work/module") in
        plain) ;;
        distance) literal_audit "$part" SliceDistance ;;
        *) echo 'unexpected frame proof dependency' >&2; exit 1 ;;
    esac
    tail -n +2 "$work/module" >"$part/Utf8BlockWords.lean"
    literal_lean "$part" Utf8BlockWords ''
    search=("$dir" "$part" "$lib")
    cp "$inputs/definitions" "$dir/MakotoPkg/Defs.lean"
    definition "$dir" "$dir/MakotoPkg/Defs.lean" MakotoPkg.Defs \
        -DautoImplicit=false -Dlinter.unusedVariables=false -DmaxRecDepth=4096
    cp "$release/utf8_block_source.lean.inc" "$dir/Utf8BlockSource.lean"
    compile "$dir" Utf8BlockSource
    cp "$work/block-controls" "$dir/Utf8BlockControls.lean"
    compile "$dir" Utf8BlockControls
    jq -cS '{mode:"block",signed:.}' "$work/block-source" >"$work/facts"
    step "$work/block" "$paths" receipt "$work/facts" "$inputs/image" "$inputs/core" "$inputs/definitions" "$part/Utf8BlockWords.lean" \
        "$part/problem.cnf" "$part/refutation.lrat" "$dir/Utf8BlockSource.lean" "$dir/Utf8BlockControls.lean"
    publish "$work/block" "$dir" utf8-block-source.json
}

input_digests() ( cd "$1" && step "$2" "$audit" hashes "$work/input-names" )
public_proof() {
    local inputs name count folder
    inputs=$(cd -- "${args[0]}" && pwd -P)
    audit=${MAKOTO_PROGRESS_AUDIT:-$(literal_build release/progress_audit)}
    MAKOTO_CONTROLS=${MAKOTO_CONTROLS:-$(literal_build release/controls)}
    MAKOTO_FRAME_CHECKS=${MAKOTO_FRAME_CHECKS:-$(literal_build release/frame_checks)}
    export MAKOTO_CONTROLS MAKOTO_FRAME_CHECKS
    local code=(release/utf8_result.sh release/utf8_block_source.sh release/string_evidence/objects.sh
        release/module_identity/resolve.sh release/guard_observer/compile.sh release/header_writer.sh
        release/controls.sh release/literal_tools.sh utf8.sh core_lrat.sh core_axioms.lean.inc
        utf8_machine/selection.json release/controls/word_cases.json release/controls/src/main.mkt
        release/controls/Kamotsu.toml ../lean/audit/Norito/Utf8Machine.lean)
    for name in block_source block_source_words result pack fullword scan_bytes scan walk_source vector_result dispatch complete; do
        code+=("release/utf8_$name.lean.inc")
    done
    sources "${code[@]}" >"$work/code"
    printf '%s\n' core artifact ofuda definitions image source-replay.jsonl >"$work/input-names"
    mkdir "$stage/inputs"
    while read -r name; do cp "$inputs/$name" "$stage/inputs/$name"; done <"$work/input-names"
    local saved=$stage/inputs block=$stage/block full=$stage/full-word
    # Both copies are compared with these digests at the end. A change that
    # reaches both of them would pass a comparison with each other.
    input_digests "$saved" "$work/given"
    bind_source "$saved"
    cp "$work/signed" "$work/binding"
    step "$work/entries" sh "$native/utf8.sh" "$saved/image" "$saved/core" --release
    jq -cS '{functions:[.fns[]|select(.name.name=="valid_utf8" and (.name.module|IN("payload","simdutf8")))
        |{name,ret,public,ensures}],specs:[.spec_fns[].name]}' "$saved/core" >"$work/contracts"
    step "$work/public" "$paths" validators "$work/contracts"

    mkdir -p "$block/audit/Norito" "$full"
    cp "$formal/audit/Norito/Utf8Machine.lean" "$block/audit/Norito/"
    (cd "$formal" && lake build --wfail Makoto.Utf8Pairs Makoto.Prelude Makoto.Proof.Termination)
    search=("$block" "$lib")
    definition "$block" "$block/audit/Norito/Utf8Machine.lean" audit.Norito.Utf8Machine -j1
    verify_blocks "$saved" "$block"

    # Collect raw registers at cutpoints using the independent evaluator.
    step "$work/ranges" "$reader" ranges "$saved/image" "$saved/core"
    step "$work/imports" "$reader" linkage "$saved/image"
    step "$work/selection" "$tables" select "$saved/core" "$native/utf8_machine/selection.json" "$work/ranges" "$saved/image"
    step "$work/requests" "$machine" release-text "$work/selection"
    step "$work/constants" "$reader" text "$saved/image" "$work/requests"
    step "$work/rows" "$machine" rows "$work/selection" "$work/imports" "$work/constants"
    step "$work/modules" "$paths" modules "$work/rows" "$release"
    search=("$stage" "$full" "$block" "$block/words" "$lib")
    jq -er '.[][0]' "$work/modules" >"$work/names"
    printf '{}' >"$work/compiled"
    record() {
        local hash
        hash=$(digest "$2")
        jq -cS --arg name "$1" --arg hash "$hash" '.+{($name):$hash}' "$work/compiled" >"$work/next"
        mv "$work/next" "$work/compiled"
    }
    record MakotoPkg.Defs "$saved/definitions"
    record audit.Norito.Utf8Machine "$block/audit/Norito/Utf8Machine.lean"
    while read -r name <&3; do
        folder=$stage
        if [[ $name = Utf8FullWord ]]; then folder=$full; fi
        jq -erj --arg name "$name" '.[]|select(.[0]==$name)[1]' "$work/modules" >"$folder/$name.lean"
        if [[ $name = Utf8FullWord ]]; then
            (IFS=:; bash "$release/header_writer.sh" --sat "$full" "$name" "${search[*]}") >"$work/assembly"
        else
            compile "$stage" "$name"
        fi
        record "$name" "$folder/$name.lean"
    done 3<"$work/names"
    jq -e --slurpfile report "$work/assembly" '.Utf8FullWord==$report[0].source' "$work/compiled" >/dev/null

    sh "$release/controls.sh" utf8 "$saved/image" "$saved/core" --release >"$work/rejected"
    count=$(($(wc -l <"$work/rejected") - 1))
    [[ $count -ge 0 && $(tail -n 1 "$work/rejected") = "$count mutations rejected." ]] ||
        { echo 'invalid linked UTF-8 rejection inventory' >&2; exit 1; }
    head -n "$count" "$work/rejected"
    archive_objects "$stage"
    cp "$work/objects" "$work/archive"
    archive_stale "$stage"
    agreed stale control
    for folder in "$inputs" "$saved"; do
        input_digests "$folder" "$work/remaining"
        cmp "$work/given" "$work/remaining" >&2 || { echo 'proof inputs changed' >&2; exit 1; }
    done
    sources "${code[@]}" >"$work/after"
    cmp "$work/code" "$work/after" >&2 || { echo 'proof source changed during verification' >&2; exit 1; }
    jq -cnS --slurpfile compiled "$work/archive" --rawfile stale "$work/stale" --slurpfile signed "$work/binding" \
        --slurpfile block "$work/block" --slurpfile entries "$work/entries" --slurpfile modules "$work/compiled" \
        --argjson rejected "$count" --slurpfile full "$work/assembly" --rawfile axioms "$stage/Utf8Complete-axioms.log" \
        --slurpfile public "$work/public" --arg stage "${stage##*/}" --slurpfile code "$work/code" '
        {mode:"public",compiled_modules:$compiled[0],stale_module_control:$stale,signed:$signed[0],block:$block[0],
         checked_entries:$entries[0],modules:$modules[0],native_mutations_rejected:$rejected,
         eight_byte_assembly:$full[0],validator_axioms:($axioms|gsub("^\\s+|\\s+$";"")),
         public_entries:($public[0]|keys_unsorted),proof_directory:$stage,code_sha256:$code[0]}' >"$work/facts"
    step "$work/receipt" "$paths" receipt "$work/facts" "$saved/image" "$saved/core" "$saved/definitions" "$saved/ofuda"
}

# Check either consumer against the exact archived proof selected by its
# public receipt. Both use the image and Core stored with that proof.
dependent() {
    local leaf receipt
    cp "$1" "$work/public"
    step "$work/leaf" "$suite" directory "$work/public"
    leaf=$(cat "$work/leaf")
    receipt=$(realpath "$1")
    validator=$(dirname "$receipt")/$leaf
    step "$work/selected" "$suite" canonical "$work/public"
    step "$work/archived" "$suite" canonical "$validator/utf8-result.json"
    cmp -s "$work/selected" "$work/archived" || { echo 'changed public UTF-8 receipt' >&2; exit 1; }
    saved=$validator/inputs
    search=("$stage" "$validator" "$validator/full-word" "$validator/block" "$validator/block/words" "$lib")
    step "$work/program" "$suite" canonical "$saved/core"
    step "$work/ranges" "$reader" ranges "$saved/image" "$work/program"
    step "$work/imports" "$reader" linkage "$saved/image"
}

words_proof() {
    local covered name pc word proof
    audit=${MAKOTO_PROGRESS_AUDIT:-$(literal_build release/progress_audit)}
    proof=$(cd -- "${args[0]}" && pwd -P)
    dependent "$proof/utf8-result.json"
    local code=(release/utf8_result.sh utf8_machine/selection.json release/utf8_words_result.lean.inc)
    sources "${code[@]}" >"$work/code"
    entry simdutf8::utf8_words "$saved/image" private
    read -r fid base <"$work/private.entry"
    jq -cS --argjson fid "$fid" '{specs:[.spec_fns[].name],requires:.fns[$fid].requires,ensures:.fns[$fid].ensures}' \
        "$work/program" >"$work/terms"
    step "$work/edits" "$paths" words "$work/terms" "$work/private"
    step "$work/selection" "$tables" select "$work/program" "$native/utf8_machine/selection.json" "$work/ranges" "$saved/image"
    covered=$("$machine" words "$work/selection" "$work/imports")
    jq -er '.[1][]|@tsv' "$work/edits" >"$work/controls"
    while IFS=$'\t' read -r name pc word <&3; do
        printf '[%s,null,%s]' "$pc" "$word" >"$work/request"
        step "$work/changed" "$paths" edit "$work/private" "$work/request"
        code_words "$work/changed" >"$work/changed-words"
        jq -cS --slurpfile code "$work/changed-words" '.entries["simdutf8::utf8_words"].code=$code[0]' \
            "$work/selection" >"$work/alternate"
        refused "private UTF-8 mutation: $name" "$machine" words "$work/alternate" "$work/imports"
    done 3<"$work/controls"
    cp "$release/utf8_words_result.lean.inc" "$stage/Utf8WordsResult.lean"
    compile "$stage" Utf8WordsResult
    sources "${code[@]}" >"$work/after"
    cmp "$work/code" "$work/after" >&2 ||
        { echo 'private UTF-8 proof source changed during verification' >&2; exit 1; }
    jq -cnS --arg directory "$validator" --slurpfile public "$work/public" --argjson base "$base" \
        --argjson covered "$covered" --slurpfile edits "$work/edits" --slurpfile code "$work/code" '
        {mode:"words",public_proof_directory:$directory,signed:$public[0].signed,entry_address:$base,
         checked_instructions:$covered,rejected_mutations:[$edits[0][1][][0]],
         rejected_source_mutations:$edits[0][0],code_sha256:$code[0]}' >"$work/facts"
    step "$work/receipt" "$paths" receipt "$work/facts" "$saved/image" "$saved/core" "$validator/utf8-result.json" "$work/private" \
        "$stage/Utf8WordsResult.lean" "$stage/Utf8WordsResult.olean" "$release/utf8_result.sh"
}

# Only the checker's diagnostic for a changed instruction counts. Its
# single line becomes the recorded reason.
refused() {
    local label=$1 status=0
    shift
    "$@" >"$work/accepted" 2>"$work/reason" || status=$?
    if [[ $status = 0 ]]; then echo "accepted $label" >&2; exit 1; fi
    [[ $status = 1 && ! -s $work/accepted && $(wc -l <"$work/reason") -eq 1 ]] ||
        { cat "$work/reason" >&2; echo "unexpected checker failure for $label" >&2; exit 1; }
}

assignment_proof() {
    local object signed fid base callee offset original new
    object=${MAKOTO_TEXT_OBJECT:-$(literal_build text_object)}
    signed=${MAKOTO_SIGNED:-$(literal_build release/signed)}
    dependent "${args[0]}"
    bind_source "$saved"
    step "$work/selection" "$tables" select "$work/program" "$native/text_object/core.json"
    step "$work/bound" "$object" bind "$work/selection"
    jq -e 'type=="number"' "$work/bound" >/dev/null
    entry simdutf8::valid_utf8 "$saved/image" scan
    read -r fid callee <"$work/scan.entry"
    entry text::assign "$saved/image" code
    read -r fid base <"$work/code.entry"
    packet() {
        code_words "$1" >"$work/changed-words"
        jq -cS --argjson base "$base" --argjson validator "$callee" --slurpfile code "$work/changed-words" \
            '{base:$base,code:$code[0],validator:$validator,copy:null,imports:(.imports|sort)}' "$work/imports" >"$work/packet"
    }
    packet "$work/code"
    step "$work/assignment" "$object" release "$work/packet"
    step "$work/post" "$signed" assign "$work/program" "$fid"
    step "$work/altered" "$signed" assign-control "$work/program" "$fid"
    jq -cS --rawfile post "$work/post" --rawfile altered "$work/altered" \
        '.observed+{words:.count,signed:$post,altered:$altered}' "$work/assignment" >"$work/document"
    step "$work/sources" "$paths" assign "$work/document" "$work/code" "$release/text_assign_result.lean.inc" \
        "$release/text_assign_control.lean.inc"
    : >"$work/rejections"
    jq -er '.[2][]|@tsv' "$work/sources" >"$work/controls"
    while IFS=$'\t' read -r offset original new <&3; do
        printf '[%s,%s,%s]' "$offset" "$original" "$new" >"$work/request"
        step "$work/changed" "$paths" edit "$work/code" "$work/request"
        packet "$work/changed"
        refused "$(printf 'changed assignment at 0x%x' "$offset")" "$object" release "$work/packet"
        jq -cnS --argjson pc "$((base+offset))" --argjson original "$original" --argjson new "$new" \
            --rawfile reason "$work/reason" '{pc:$pc,original:$original,replacement:$new,reason:($reason|rtrimstr("\n"))}' \
            >>"$work/rejections"
    done 3<"$work/controls"
    archive_compare "$work/public" "$validator"
    agreed compare compare
    cp "$release/span_heap.lean.inc" "$stage/SpanHeap.lean"
    compile "$stage" SpanHeap
    jq -erj '.[0]' "$work/sources" >"$stage/TextAssignResult.lean"
    compile "$stage" TextAssignResult
    jq -erj '.[1]' "$work/sources" >"$stage/TextAssignControl.lean"
    compile "$stage" TextAssignControl
    archive_compare "$work/public" "$validator"
    agreed compare compare
    archive_objects "$stage"
    cp "$work/objects" "$work/archive"
    archive_stale "$stage"
    agreed stale control
    jq -cnS --slurpfile signed "$work/signed" --argjson start "$base" --argjson validator "$callee" \
        --slurpfile observed "$work/assignment" --slurpfile controls "$work/rejections" --arg stage "${stage##*/}" \
        --slurpfile compiled "$work/archive" --rawfile stale "$work/stale" '
        {mode:"assign",signed:$signed[0],start:$start,validator:$validator,reachable_words:$observed[0].count,
         observed:$observed[0].observed,native_controls:$controls,proof_directory:$stage,
         compiled_modules:$compiled[0],stale_module_control:$stale}' >"$work/facts"
    step "$work/receipt" "$paths" receipt "$work/facts" "$saved/image" "$saved/core" "$work/public" "$work/code" "$work/post" \
        "$stage/TextAssignResult.lean" "$stage/TextAssignControl.lean" "$stage/SpanHeap.lean"
}

if [[ $mode = block ]]; then
    inputs=$(cd -- "${args[0]}" && pwd -P)
    verify_blocks "$inputs" "$out"
    jq -r .theorem "$work/block"
    finished=yes
    exit 0
fi
stage=$(mktemp -d "$out/proofs-XXXXXXXX")
case $mode in
    public) public_proof; result=utf8-result.json ;;
    words) words_proof; result=utf8-words-result.json ;;
    assign) assignment_proof; result=text-assign-result.json ;;
esac
publish "$work/receipt" "$stage" "$result"
# The outer copy names its archive, including for the private scanner.
jq -cS --arg stage "${stage##*/}" '.+{proof_directory:$stage}' "$work/receipt" >"$work/outer"
publish "$work/outer" "$out" "$result"
if [[ $mode = assign ]]; then
    jq -r '"\(.theorem) \(.reachable_words) \(.native_controls|length)"' "$work/receipt"
fi
finished=yes
