#!/usr/bin/env bash
# Replay the primitive equations, linked header and arbitrary-offset word store.
set -euo pipefail
usage() { echo 'usage: bash header_writer.sh FRAME_PROOFS WRITERS OUT'; }
invalid() { usage >&2; exit 2; }
native=$(cd "$(dirname "$0")/.." && pwd -P)
mode=word
case ${1:-} in
    -h|--help) usage; exit 0 ;;
    --frame-entries) mode=all; shift; [[ $# = 1 ]] || invalid ;;
    --primitive-modules) mode=primitive; shift; [[ $# = 2 ]] || invalid ;;
    --sat) mode=sat; shift; [[ $# = 3 && $2 =~ ^[A-Za-z_][A-Za-z_0-9]*$ ]] || invalid ;;
    *) [[ $# = 3 ]] || invalid ;;
esac
for arg in "$@"; do [[ -n $arg && $arg != -* ]] || invalid; done
work=$(mktemp -d "${TMPDIR:-/tmp}/header-writer.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
checker=${MAKOTO_FRAME_CHECKS:-$(literal_build release/frame_checks)}
sat() {
    literal_lean "$1" "$2" '' "$search" >"$1/$2.log" 2>&1 || {
        head -c 5000 "$1/$2.log" >&2
        return 1
    }
}
if [[ $mode = sat ]]; then
    # Callers that still build their symbolic terms with the interpreter.
    folder=$(cd "$1" && pwd -P)
    search=$3
    sat "$folder" "$2"
    "$checker" sat-report "$folder" "$2.lean"
    exit 0
fi
compile() {
    sh "$release/guard_observer/compile.sh" "$out/$1.lean" "$out" "$search"
}
observe() {
    sh "$native/core_observe.sh" frame "$1" "$work/image" "$work/artifact" "$2"
}
project=${MAKOTO_TERM_PROJECTION:-$(literal_build release/term_projection)}
MAKOTO_CORE_OBSERVER=${MAKOTO_CORE_OBSERVER:-$(literal_build core_observer)}
export MAKOTO_CORE_OBSERVER
primitive_modules() {
    "$checker" primitives "$work/artifact" >"$work/selected"
    observe primitive "$work/selected" >"$work/traces"
    for i in 0 1; do
        jq -ce --argjson i "$i" --slurpfile selected "$work/selected" \
            '.[$i]+{name:$selected[0][$i][2]}' "$work/traces" >"$work/request"
        "$project" primitive "$work/request" >"$work/$i"
    done
    { cat "$work/0"; printf '\n\n'; cat "$work/1"; } >"$work/blocks"
    "$checker" modules "$work/blocks" "$release/frame_primitives.lean.inc" "$native/core_axioms.lean.inc"
}
if [[ $mode = primitive ]]; then
    cp "$1" "$work/image"
    cp "$2" "$work/artifact"
    primitive_modules
    exit 0
fi
frame=$(cd "$1" && pwd -P)
inputs=$frame/inputs
header=$frame/header
primitives=$frame/primitives
writers=$frame/writers
word=$frame/word
if [[ $mode = word ]]; then
    writers=$(cd "$2" && pwd -P)
    mkdir -p -- "$3"
    word=$(cd "$3" && pwd -P)
fi
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
MAKOTO_FRAME_TRACE=${MAKOTO_FRAME_TRACE:-$(literal_build frame_trace)}
MAKOTO_HEADER_RECEIPTS=${MAKOTO_HEADER_RECEIPTS:-$(literal_build release/header_receipts)}
export MAKOTO_IMAGE_READER MAKOTO_CORE_TABLES MAKOTO_FRAME_TRACE MAKOTO_HEADER_RECEIPTS
export MAKOTO_TERM_PROJECTION=$project
signed=${MAKOTO_SIGNED:-$(literal_build release/signed)}
revision=${MAKOTO_REVISION:-$(literal_build release/revision)}
lib=$(cd "$formal/.lake/build/lib/lean" && pwd -P)
audit=$native/core_axioms.lean.inc
for name in image artifact core ofuda definitions source-replay.jsonl; do cp "$inputs/$name" "$work/$name"; done
cmp "$work/definitions" "$header/MakotoPkg/Defs.lean" >&2
"$MAKOTO_IMAGE_READER" ranges "$work/image" "$work/artifact" >"$work/ranges"
"$MAKOTO_CORE_TABLES" select "$work/artifact" "$native/frame_trace/bounded.json" \
    "$work/ranges" "$work/image" >"$work/selection"
"$MAKOTO_HEADER_RECEIPTS" identity "$work/image" "$work/core" "$work/artifact" \
    "$work/ofuda" "$work/definitions" "$work/selection" >"$work/ids"
echo '[]' >"$work/empty"
"$MAKOTO_FRAME_TRACE" inspect_header_bounded "$work/selection" "$work/empty" bounded >/dev/null
"$MAKOTO_CORE_TABLES" source "$work/core" "$work/artifact" "$work/ofuda" "$work/source-replay.jsonl" >"$work/source"
"$MAKOTO_CORE_TABLES" compare "$work/core" "$work/artifact" >"$work/transfer"
"$MAKOTO_IMAGE_READER" linked "$work/image" "$work/core" "$work/image" "$work/artifact" >"$work/mapped"
"$revision" binding "$work/source" "$work/mapped" "$work/transfer" >"$work/signed"

prove_primitives() {
    local key module
    out=$primitives
    mkdir -p "$out/offset" "$out/crc" "$out/audit/Norito"
    search=$out:$header:$lib
    primitive_modules >"$work/modules"
    jq -erj '.FramePrimitiveProjection' "$work/modules" >"$out/FramePrimitiveProjection.lean"
    compile FramePrimitiveProjection
    for key in offset crc; do
        if [[ $key = offset ]]; then module=NativeOffset; else module=NativeCrc; fi
        jq -erj --arg module "$module" '.[$module]' "$work/modules" >"$out/$key/$module.lean"
        literal_lean "$out/$key" "$module" '' "$search"
        search=$out/$key:$search
    done
    cp "$formal/audit/Norito/Crc64Contract.lean" "$out/audit/Norito/"
    (cd "$formal"
     export LEAN_PATH=$search
     stem=$out/audit/Norito/Crc64Contract
     lean -DwarningAsError=true -R "$out" -o "$stem.olean" "$stem.lean"
     leanchecker audit.Norito.Crc64Contract)
    jq -erj '.FramePrimitiveSource' "$work/modules" >"$out/FramePrimitiveSource.lean"
    compile FramePrimitiveSource
    "$checker" primitive-report "$work" "$out" >"$work/primitive"
    cp "$work/primitive" "$out/frame-primitives.json"
}

# Bind both observations to one ARM instruction stream. Neither the changed
# instruction nor its byte offset is supplied by the interpreter.
word_terms() {
    "$checker" word-bytes "$work" >"$work/words"
    "$project" word-edit "$work/words" >"$work/edit"
    "$checker" word-change "$work" >"$work/changed-code"
    observe word "$work/changed-code" >"$work/word-trace"
}
word_source() {
    jq -ce --argjson i "$1" --rawfile audit "$audit" '.[$i]+{$audit}' "$work/word-trace" >"$work/request"
    "$project" word "$work/request"
}

prove_writers() {
    local label entry module key
    out=$writers
    mkdir -p "$out/word" "$out/bits" "$out/Plain" "$out/Padded" "$out/seal_frame" "$out/write_frame"
    cp "$header/header-source.json" "$work/header"
    cp "$release/frame_checks/writer.json" "$work/writer-contract"
    "$checker" writer-inputs "$work" >"$work/obligations"
    "$checker" changed-magic "$work/artifact" >"$work/changed"
    sh "$release/link_slot_memory_header.sh" "$work/image" "$work/artifact" "$out/physical" >/dev/null
    search=$out:$header:$primitives:$primitives/offset:$primitives/crc:$lib
    "$signed" header-body "$work/artifact" >"$work/body"
    "$checker" header-model "$release/header_writer_model.lean.inc" "$work/body" >"$out/HeaderWriterModel.lean"
    compile HeaderWriterModel
    word_source 0 >"$out/word/HeaderWordStore.lean"
    search=$out/word:$search
    sat "$out/word" HeaderWordStore
    "$checker" header-bits "$release/header_writer_bits.lean.inc" "$audit" >"$out/bits/HeaderStoreWordBits.lean"
    search=$out/bits:$search
    sat "$out/bits" HeaderStoreWordBits

    "$MAKOTO_IMAGE_READER" linkage "$work/image" >"$work/linkage"
    "$MAKOTO_CORE_TABLES" select "$work/artifact" "$native/frame_trace/header.json" \
        "$work/ranges" "$work/image" >"$work/header-table"
    for label in Plain Padded; do
        if [[ $label = Plain ]]; then key=plain; else key=padded; fi
        "$MAKOTO_FRAME_TRACE" write_header "$work/header-table" "$work/linkage" header-written "$key" >"$work/trace"
        jq -ce --rawfile audit "$audit" --rawfile template "$release/term_projection/header_written.lean.inc" \
            '.+{$template,$audit}' "$work/trace" >"$work/request"
        "$project" header-written "$work/request" >"$out/$label/Written$label.lean"
        search=$out/$label:$out/physical/$label:$search
        sat "$out/$label" "Written$label"
    done
    "$MAKOTO_FRAME_TRACE" write_header "$work/header-table" "$work/linkage" >"$work/trace"
    jq -e '.[-1].mutation_checks' "$work/trace" >"$work/native_header"

    printf '["_mk_crc64_xz_copy"]' >"$work/symbol"
    "$MAKOTO_IMAGE_READER" code "$work/image" "$work/symbol" >"$work/links"
    "$MAKOTO_CORE_TABLES" select "$work/artifact" "$native/frame_trace/writer.json" \
        "$work/ranges" "$work/image" >"$work/writer-table"
    for entry in seal_frame write_frame; do
        "$MAKOTO_FRAME_TRACE" "$entry" "$work/writer-table" "$work/links" refusal >"$work/trace"
        jq -ce --rawfile audit "$audit" '.+{$audit}' "$work/trace" >"$work/request"
        "$project" refusal "$work/request" >"$work/packet"
        module=$(jq -er '.[0]' "$work/packet")
        [[ $module =~ ^(Seal|Copy)WriterRefusal$ ]] || return 1
        jq -ejr '.[1]' "$work/packet" >"$out/$entry/$module.lean"
        search=$out/$entry:$search
        sat "$out/$entry" "$module"
        "$MAKOTO_FRAME_TRACE" "$entry" "$work/writer-table" "$work/links" >"$work/trace"
        jq -e '.[-1].mutation_checks' "$work/trace" >"$work/$entry"
    done
    cp "$release/header_writer_post.lean.inc" "$out/HeaderWriterPost.lean"
    # The seal branch has an empty proof suffix. Preserve its indentation
    # because the signed archive records the exact theorem source bytes.
    : >"$work/seal-suffix"
    "$checker" header-model "$release/header_writer_refusal.lean.inc" "$work/seal-suffix" >"$out/HeaderWriterRefusal.lean"
    cp "$release/header_writer_join.lean.inc" "$out/HeaderWriterLink.lean"
    compile HeaderWriterPost
    compile HeaderWriterRefusal
    compile HeaderWriterLink
    "$signed" header "$work/artifact" >"$work/post"
    "$checker" open-source "$release/header_writer_clauses.lean.inc" "$work/post" >"$out/HeaderWriterClauses.lean"
    compile HeaderWriterClauses
    "$signed" header-body "$work/changed" >"$work/changed-body"
    "$checker" header-model "$release/header_writer_model.lean.inc" "$work/changed-body" >"$work/changed-model"
    "$checker" header-control "$work/changed-model" "$release/header_writer_control.lean.inc" >"$out/HeaderWriterControl.lean"
    compile HeaderWriterControl
    cmp "$primitives/frame-primitives.json" "$work/primitive" >&2
    cmp "$header/header-source.json" "$work/header" >&2
    "$checker" writer-report "$work" "$out" >"$work/writer-result"
    cp "$work/writer-result" "$out/header-writer.json"
}

word_inputs() {
    cp "$writers/header-writer.json" "$work/writer"
    jq -ce --slurpfile ids "$work/ids" --slurpfile writer "$work/writer" \
        '{ids:$ids[0],writer:$writer[0],obligations}' "$work/ofuda" >"$work/request"
    "$project" word-inputs "$work/request" >"$work/word-base"
}
prove_word() {
    out=$word
    mkdir -p "$out/native"
    search=$out:$out/native:$writers:$writers/bits:$header:$lib
    word_source 1 >"$out/native/FrameWordRange.lean"
    sat "$out/native" FrameWordRange
    "$signed" word-body "$work/artifact" >"$work/word-body"
    "$signed" word "$work/artifact" >"$work/word-post"
    jq -ce --rawfile template "$release/frame_word_source.lean.inc" \
        --rawfile body "$work/word-body" --rawfile clauses "$work/word-post" '
        [.fns[]|select(.name=={module:"frame",name:"write_word"})]
        |select(length==1)|.[0]|{ret,public,ensures:(.ensures|length),$body,$clauses,$template}' \
        "$work/artifact" >"$work/request"
    "$project" word-source "$work/request" >"$out/FrameWordSource.lean"
    compile FrameWordSource
    word_source 2 >"$work/altered"
    jq -Rsc '.' "$work/altered" >"$work/control"
    "$project" word-control "$work/control" >"$out/FrameWordRangeControl.lean"
    compile FrameWordRangeControl
    "$checker" word-report "$work" "$out" >"$work/report"
    cmp "$writers/header-writer.json" "$work/writer" >&2
    cmp "$work/definitions" "$header/MakotoPkg/Defs.lean" >&2
    for name in image artifact core ofuda definitions source-replay.jsonl; do cmp "$inputs/$name" "$work/$name" >&2; done
    [[ ! -d $out/frame-word.json ]] || return 1
    mv "$work/report" "$out/frame-word.json"
}
if [[ $mode = all ]]; then
    prove_primitives
    word_terms
    prove_writers
    word_inputs
else
    word_inputs
    word_terms
fi
prove_word
if [[ $mode = word ]]; then
    jq -r '"Checked \(.private_routine) against all of its signed postconditions."' "$word/frame-word.json"
fi
