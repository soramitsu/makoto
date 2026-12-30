# shellcheck shell=bash
# Qualify the frozen Core and image before projecting any reader or writer.
# The caller supplies the source folder, work area, and image snapshot.
: "${native:?}" "${inputs:?}" "${work:?}" "${image:?}"
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
MAKOTO_FRAME_TRACE=${MAKOTO_FRAME_TRACE:-$(literal_build frame_trace)}
MAKOTO_TERM_PROJECTION=${MAKOTO_TERM_PROJECTION:-$(literal_build release/term_projection)}
export MAKOTO_IMAGE_READER MAKOTO_CORE_TABLES MAKOTO_FRAME_TRACE MAKOTO_TERM_PROJECTION
headers=${MAKOTO_HEADER_RECEIPTS:-$(literal_build release/header_receipts)}
suite=${MAKOTO_STRING_EVIDENCE:-$(literal_build release/string_evidence)}
revision=${MAKOTO_REVISION:-$(literal_build release/revision)}
for filename in core artifact definitions ofuda source-replay.jsonl; do
    cp "$inputs/$filename" "$work/$filename"
done
core=$work/artifact
"$MAKOTO_IMAGE_READER" ranges "$image" "$core" >"$work/ranges"
"$MAKOTO_CORE_TABLES" select "$core" "$native/frame_trace/bounded.json" \
    "$work/ranges" "$image" >"$work/selection"
"$headers" identity "$image" "$work/core" "$core" "$work/ofuda" \
    "$work/definitions" "$work/selection" >"$work/ids"
printf '[]' >"$work/empty"
"$MAKOTO_FRAME_TRACE" inspect_header_bounded "$work/selection" "$work/empty" bounded >/dev/null
"$MAKOTO_CORE_TABLES" source "$work/core" "$core" "$work/ofuda" "$work/source-replay.jsonl" >"$work/identity"
"$suite" canonical "$work/core" >"$work/checked"
"$suite" canonical "$core" >"$work/canonical"
"$MAKOTO_CORE_TABLES" compare "$work/checked" "$work/canonical" >"$work/transfer"
"$MAKOTO_IMAGE_READER" linked "$image" "$work/core" "$image" "$core" >"$work/linked"
"$revision" binding "$work/identity" "$work/linked" "$work/transfer" >"$work/signed"
