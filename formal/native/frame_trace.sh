#!/bin/sh
# Prove a public frame entry against a linked image.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() { echo 'usage: frame_trace.sh IMAGE CORE --output DIR --entry write_header|seal_frame|write_frame|inspect_header|open_frame'; }
invalid() { usage >&2; exit 2; }
image='' core='' output='' entry=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --entry|--output)
            [ "$#" -ge 2 ] || invalid
            case "$1" in --entry) entry=$2 ;; --output) output=$2 ;; esac
            shift ;;
        --output=*) output=${1#*=} ;;
        --entry=*) entry=${1#*=} ;;
        -*) invalid ;;
        *) if [ -z "$image" ]; then image=$1
           elif [ -z "$core" ]; then core=$1
           else invalid
           fi ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$output" ] || invalid
case "$entry" in
    write_header) selection=header ;;
    seal_frame|write_frame) selection=writer ;;
    inspect_header|open_frame) selection=reader ;;
    *) invalid ;;
esac
work=$(mktemp -d "${TMPDIR:-/tmp}/frame-obligation.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
. "$native/release/literal_tools.sh"

reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
machine=${MAKOTO_FRAME_TRACE:-$(literal_build frame_trace)}
renderer=${MAKOTO_FRAME_OBLIGATIONS:-$(literal_build frame_obligations)}
cp "$image" "$work/image"
cp "$core" "$work/core"
"$reader" ranges "$work/image" "$work/core" > "$work/ranges"
if [ "$entry" = write_header ]; then
    "$reader" linkage "$work/image" > "$work/links"
else
    echo '["_mk_crc64_xz_copy"]' > "$work/keys"
    "$reader" code "$work/image" "$work/keys" > "$work/links"
fi
if [ "$selection" = reader ] && jq -e 'any(.fns[]; .name.module == "frame" and .name.name == "inspect_header_bounded")' "$work/core" >/dev/null; then
    selection=stream
fi
"$tables" select "$work/core" "$native/frame_trace/$selection.json" \
    "$work/ranges" "$work/image" > "$work/selection"
"$machine" "$entry" "$work/selection" "$work/links" > "$work/packet"
mkdir -p "$output"
output=$(CDPATH='' cd -- "$output" && pwd -P)
case "$entry" in
    write_header)
        frame_theorem "$output/plain" HeaderCandidate header 0
        frame_theorem "$output/padded" HeaderCandidate header 1 ;;
    seal_frame|write_frame)
        if [ "$entry" = write_frame ]; then literal_audit "$output" SliceDistance; fi
        frame_theorem "$output" FrameWriteCandidate frame 0 ;;
    inspect_header|open_frame)
        if [ "$entry" = open_frame ]; then literal_audit "$output/padding" FramePadding; fi
        frame_theorem "$output" FrameReadCandidate reader 0 ;;
esac >&2
jq -ec '.[-1]' "$work/packet" > "$work/report"
"$machine" report "$work/report"
