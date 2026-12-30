#!/usr/bin/env bash
# Send the original and changed Core to the same signed clause reader. The
# interpreter supplies only the complete-slot terms for the initializer.
set -euo pipefail
[[ $# = 3 ]] || exit 2
mode=$1
case $mode in start|seal) ;; *) exit 2 ;; esac
work=$(cd "$2" && pwd -P)
binder=$(realpath "$3")
native=$(cd "$(dirname "$0")/../.." && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
signed=${MAKOTO_SIGNED:-$(literal_build release/signed)}
project=${MAKOTO_TERM_PROJECTION:-$(literal_build release/term_projection)}
id=$(jq -er '.[0]' "$work/ids")
"$binder" changed "$work/ids" >"$work/changed-core"
"$signed" "$mode" "$work/inputs/core" "$id" >"$work/post"
"$signed" "$mode" "$work/changed-core" "$id" >"$work/changed-post"

if [[ $mode = start ]]; then
    "${PYTHON:-python3}" -IB "$native/core_verify.py" --observe-initializer "$work"
    "$project" encoder "$work/initializer-0" >"$work/initial"
    : >"$work/models"
    for i in {1..8}; do
        "$project" encoder "$work/initializer-$i" >"$work/model"
        jq -Rsc . "$work/model" >>"$work/models"
    done
    jq -nce --rawfile signed "$work/post" --rawfile changed "$work/changed-post" \
        --rawfile projection "$work/initial" --slurpfile models "$work/models" \
        '{$signed,$changed,$projection,$models}' >"$work/projection"
    exit 0
fi
export MAKOTO_TERM_PROJECTION=$project
tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
machine=${MAKOTO_FRAME_TRACE:-$(literal_build frame_trace)}
image=$work/inputs/image
core=$work/inputs/core
bash "$release/header_writer.sh" --primitive-modules "$image" "$core" >"$work/primitive"
jq -ejr '.FramePrimitiveProjection' "$work/primitive" >"$work/FramePrimitiveProjection"
"$tables" select "$core" "$native/frame_trace/writer.json" "$work/ranges" "$image" >"$work/original"
"$binder" child-view "$work/child" "$work/original" >"$work/altered"
printf '["_mk_crc64_xz_copy"]' >"$work/key"
"$reader" code "$image" "$work/key" >"$work/links"
for table in original altered; do
    "$machine" seal_frame "$work/$table" "$work/links" refusal >"$work/trace"
    jq -ce --rawfile audit "$native/core_axioms.lean.inc" '.+{$audit}' "$work/trace" >"$work/request"
    "$project" refusal "$work/request" >"$work/packet"
    jq -ejr 'select(.[0]=="SealWriterRefusal")|.[1]' "$work/packet" >"$work/$table-refusal"
done
mv "$work/original-refusal" "$work/SealWriterRefusal"
jq -ce --slurpfile pc "$work/address" --slurpfile ids "$work/ids" \
    --rawfile signed "$work/post" --rawfile changed "$work/changed-post" \
    --rawfile projected "$work/SealWriterRefusal" --rawfile refusal "$work/altered-refusal" '
    select($projected!=$refusal and .ids["frame::seal_frame"]==$ids[0][1]) |
    {$signed,$changed,pc:$pc[0],child:.entries["frame::seal_frame"].base,$refusal}' \
    "$work/original" >"$work/projection"
