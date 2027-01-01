#!/usr/bin/env bash
# Rebind each proof stage to its retained declarations and checked modules.
set -euo pipefail
native=$(cd "$(dirname "$0")/../.." && pwd -P)
usage() {
    echo 'usage: sh frame_success_crc.sh FRAME CRC OUTPUT'
    echo '       sh frame_open_source.sh FRAME OUTPUT'
}
invalid() { usage >&2; exit 2; }
mode=$1
shift
case ${1:-} in -h|--help) usage; exit 0 ;; esac
prior=
# The enclosing proof has a caller record before the final archive exists.
if [[ ${1:-} = --prior ]]; then
    [[ $# -ge 2 ]] || invalid
    prior=$2
    shift 2
fi
case $mode in
    crc) [[ $# = 3 ]] || invalid ;;
    open|success) [[ $# = 2 ]] || invalid ;;
    *) invalid ;;
esac
for arg in "$@"; do [[ -n $arg && $arg != -* ]] || invalid; done
frame=$(cd "$1" && pwd -P)
if [[ $mode = crc ]]; then crc=$(cd "$2" && pwd -P); fi
mkdir -p -- "${!#}"
out=$(cd "${!#}" && pwd -P)
work=$(mktemp -d "$out/.frame.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
checker=${MAKOTO_FRAME_CHECKS:-$(literal_build release/frame_checks)}
if [[ -z $prior && $mode != success ]]; then
    prior=$frame/frame-contracts.json
    leaf=$("$checker" archive "$prior")
    if [[ $leaf != . ]]; then
        frame=$frame/$leaf
        if [[ $mode = crc ]]; then prior=$frame/frame-contracts.json; fi
    fi
fi
if [[ -n $prior ]]; then cp "$prior" "$work/prior"; fi
inputs=$frame/inputs
for name in image core artifact ofuda definitions; do cp "$inputs/$name" "$work/$name"; done
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
MAKOTO_FRAME_TRACE=${MAKOTO_FRAME_TRACE:-$(literal_build frame_trace)}
MAKOTO_TERM_PROJECTION=${MAKOTO_TERM_PROJECTION:-$(literal_build release/term_projection)}
export MAKOTO_IMAGE_READER MAKOTO_CORE_TABLES MAKOTO_FRAME_TRACE MAKOTO_TERM_PROJECTION
headers=${MAKOTO_HEADER_RECEIPTS:-$(literal_build release/header_receipts)}
"$MAKOTO_IMAGE_READER" ranges "$work/image" "$work/artifact" >"$work/ranges"
"$MAKOTO_CORE_TABLES" select "$work/artifact" "$native/frame_trace/bounded.json" \
    "$work/ranges" "$work/image" >"$work/selection"
"$headers" identity "$work/image" "$work/core" "$work/artifact" "$work/ofuda" \
    "$work/definitions" "$work/selection" >"$work/ids"
printf '[]' >"$work/empty"
"$MAKOTO_FRAME_TRACE" inspect_header_bounded "$work/selection" "$work/empty" bounded >/dev/null
primitives=$frame/primitives
success=$frame/success
writers=$frame/writers
lib=$(cd "$formal/.lake/build/lib/lean" && pwd -P)
common=("$frame/word" "$frame/word/native" "$writers" "$writers/Plain" "$writers/Padded"
        "$writers/word" "$writers/bits" "$writers/seal_frame" "$writers/write_frame"
        "$writers/physical/Plain" "$writers/physical/Padded" "$frame/header")
tail_paths=("$primitives" "$primitives/offset" "$primitives/crc")
if [[ $mode = open ]]; then
    linked=$frame/native-frame
    crc=$frame/native/crc-copy
fi
# Lean resolves one root per namespace. Keep the two audit branches together.
if [[ $mode != success ]]; then
    mkdir -p "$out/audit/Norito"
    cp "$primitives/audit/Norito/Crc64Contract.olean" "$out/audit/Norito/"
    for name in Crc64Machine Crc64Residual Crc64Schedule; do
        cp "$crc/machine/audit/Norito/$name.olean" "$out/audit/Norito/"
    done
fi
compile() {
    if [[ $# = 2 ]]; then cp "$release/$2.lean.inc" "$out/$1.lean"; fi
    sh "$release/guard_observer/compile.sh" "$out/$1.lean" "$out" "$search"
}
path_list() { local IFS=:; search="$*"; }

missing_calls() {
    local mode=$1
    jq -ceS --arg entry "frame::$mode" --slurpfile links "$work/links" '
        .entries as $f | $f[$entry] + {targets:[$f["frame::write_header"].base,$links[0][0][0],
                                              $f["frame::write_word"].base]}' "$work/writer-table" >"$work/targets"
    "$MAKOTO_TERM_PROJECTION" calls "$work/targets" >"$work/edits"
    jq -ceS --slurpfile edits "$work/edits" '.edits=$edits[0]' "$work/writer-table" >"$work/modified"
    "$MAKOTO_FRAME_TRACE" "$mode" "$work/modified" "$work/links" missing-controls >"$work/$mode"
}

writer_table() {
    printf '["_mk_crc64_xz_copy"]' >"$work/symbol"
    "$MAKOTO_IMAGE_READER" code "$work/image" "$work/symbol" >"$work/links"
    "$MAKOTO_CORE_TABLES" select "$work/artifact" "$native/frame_trace/writer.json" \
        "$work/ranges" "$work/image" >"$work/writer-table"
}

success_proof() {
    local signed mode operation label folder module
    cp "$frame/header/header-source.json" "$work/header"
    cp "$frame/word/frame-word.json" "$work/word"
    cp "$primitives/frame-primitives.json" "$work/primitives"
    cp "$writers/header-writer.json" "$work/writer"
    jq -cS --slurpfile header "$work/header" --slurpfile writer "$work/writer" \
        --slurpfile word "$work/word" --slurpfile primitives "$work/primitives" \
        '{ids:.,header:$header[0],writer:$writer[0],word:$word[0],primitives:$primitives[0]}' \
        "$work/ids" >"$work/request"
    "$MAKOTO_TERM_PROJECTION" success-inputs "$work/request" >"$work/base"
    signed=${MAKOTO_SIGNED:-$(literal_build release/signed)}
    "$signed" public "$work/artifact" >"$work/post"
    path_list "$out" "${common[@]}" "${tail_paths[@]}" "$lib"
    jq -cn --rawfile template "$release/frame_success.lean.inc" '{template:$template}' >"$work/parts"
    "$MAKOTO_TERM_PROJECTION" parts "$work/parts" >"$out/FrameSuccessParts.lean"
    compile FrameSuccessParts
    "$checker" success-source "$release/frame_success_clauses.lean.inc" "$work/post" >"$out/FrameSuccessClauses.lean"
    compile FrameSuccessClauses
    writer_table
    for mode in seal_frame write_frame; do
        for operation in actions admission; do
            if [[ $operation = actions ]]; then
                label=actions
                "$MAKOTO_FRAME_TRACE" "$mode" "$work/writer-table" "$work/links" actions >"$work/trace"
            else
                label=domain
                jq -cn --arg mode "$mode" '{seal:($mode=="seal_frame")}' >"$work/trace"
            fi
            jq -cS --rawfile audit "$native/core_axioms.lean.inc" '.+{audit:$audit}' "$work/trace" >"$work/job"
            "$MAKOTO_TERM_PROJECTION" "$operation" "$work/job" >"$work/packet"
            module=$(jq -er '.[0]' "$work/packet")
            [[ $module =~ ^Frame(Seal|Copy)(Actions|Admission)$ ]] || return 1
            folder=$out/$mode-$label
            mkdir -p "$folder"
            jq -ejr '.[1]' "$work/packet" >"$folder/$module.lean"
            sat "$folder" "$module"
        done
        missing_calls "$mode"
    done
    path_list "$search" "$out/seal_frame-actions" "$out/seal_frame-domain" \
        "$out/write_frame-actions" "$out/write_frame-domain"
    compile FrameSuccessMemory frame_success_memory
    compile FrameSuccessLink frame_success_link
    compile FrameSuccessPhysical frame_success_physical
    cmp "$frame/header/header-source.json" "$work/header"
    cmp "$frame/word/frame-word.json" "$work/word"
    cmp "$primitives/frame-primitives.json" "$work/primitives"
    cmp "$writers/header-writer.json" "$work/writer"
}

writer() {
    cp "$success/frame-success.json" "$work/public"
    cp "$crc/crc64-copy-result.json" "$work/crc"
    writer_table
    "$checker" crc-input "$work" "$crc" >"$work/request"
    "$checker" caller "$work/request" "$crc/CrcCopyResult.lean" \
        "$release/crc64_memory_result.lean.inc" >"$work/response"
    jq -aeS '.[0]' "$work/response" >"$out/frame-caller.json"
    jq -ce '.[1]' "$work/response" >"$work/base"
    path_list "$out" "$success" "$success/seal_frame-actions" "$success/seal_frame-domain" \
        "$success/write_frame-actions" "$success/write_frame-domain" "${common[@]}" "${tail_paths[@]}" \
        "$crc" "$crc/machine" "$crc/../direct-qualified" "$lib"
    compile FrameSuccessLink frame_success_link
    compile FrameSuccessPhysical frame_success_physical
    compile FrameSuccessCalls frame_success_calls
    compile FrameSuccessCrc frame_success_crc
    compile FrameOpenChecksum frame_open_crc
    missing_calls seal_frame
    missing_calls write_frame
    cmp "$work/public" "$success/frame-success.json"
    cmp "$work/crc" "$crc/crc64-copy-result.json"
    "$checker" crc-input "$work" "$crc" >"$work/after"
    cmp "$work/request" "$work/after"
}

project() {
    sh "$release/term_projection/linked.sh" "$work/image" "$work/artifact" "$1"
}
sat() {
    literal_lean "$1" "$2" '' "$search" >"$1/$2.log" 2>&1 || {
        head -c 5000 "$1/$2.log" >&2
        return 1
    }
}

reader() {
    local signed id
    cp "$linked/frame-success-crc.json" "$work/writers"
    "$checker" open-input "$work" "$linked" >"$work/request"
    "$MAKOTO_TERM_PROJECTION" open-inputs "$work/request" >"$work/base"
    literal_audit "$out" FramePadding
    path_list "$out" "$out/observed" "$out/calls" "$linked" "$crc" "$crc/machine" \
        "$crc/../direct-qualified" "$success" "$success/write_frame-actions" "$success/seal_frame-actions" \
        "$success/seal_frame-domain" "$success/write_frame-domain" "${common[@]}" \
        "$frame/header/header" "$frame/header/bounds" "${tail_paths[@]}" "$lib"
    mkdir -p "$out/observed" "$out/calls"
    project open-result >"$work/observation"
    head -n 1 "$work/observation" >"$work/native"
    tail -n +2 "$work/observation" >"$out/observed/FrameOpenObserved.lean"
    sat "$out/observed" FrameOpenObserved
    project open-calls >"$out/calls/FrameOpenCalls.lean"
    sat "$out/calls" FrameOpenCalls
    signed=${MAKOTO_SIGNED:-$(literal_build release/signed)}
    id=$("$checker" open-entry "$work/artifact")
    "$signed" open-reader "$work/artifact" "$id" >"$work/post"
    "$checker" open-source "$release/frame_open_source.lean.inc" "$work/post" >"$out/FrameOpenSource.lean"
    compile FrameOpenSource
    compile FrameOpenLink frame_open_link
    compile FrameOpenMemory frame_open_memory
    project comparison-controls >"$work/mutations"
    cmp "$work/writers" "$linked/frame-success-crc.json"
    "$checker" open-input "$work" "$linked" >"$work/after"
    cmp "$work/request" "$work/after"
}

if [[ $mode = crc ]]; then
    writer
    name="frame-success-crc.json"
elif [[ $mode = success ]]; then
    success_proof
    name="frame-success.json"
else
    reader
    name="open-frame-source.json"
fi
if [[ -n $prior ]]; then cmp "$prior" "$work/prior"; fi
for key in image core artifact ofuda definitions; do cmp "$inputs/$key" "$work/$key"; done
"$checker" "$mode-report" "$work" "$out" >"$work/result"
[[ ! -d $out/$name ]] || exit 1
mv "$work/result" "$out/$name"
if [[ $mode = crc ]]; then
    jq -r '"Checked both signed frame writer successes with the CRC return and byte transfers in \(.image_sha256)."' "$out/$name"
elif [[ $mode = open ]]; then
    jq -r '.theorem' "$out/$name"
fi
