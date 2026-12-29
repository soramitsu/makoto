#!/bin/sh
# Prove every selected closed frame fixture against its linked instructions.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() { echo 'usage: frame_closed.sh IMAGE CORE --output DIR'; }
invalid() { usage >&2; exit 2; }
image='' core='' output=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --output) [ "$#" -ge 2 ] || invalid; output=$2; shift ;;
        --output=*) output=${1#*=} ;;
        -*) invalid ;;
        *) if [ -z "$image" ]; then image=$1
           elif [ -z "$core" ]; then core=$1
           else invalid
           fi ;;
    esac
    shift
done
[ -n "$image" ] && [ -n "$core" ] && [ -n "$output" ] || invalid
work=$(mktemp -d "${TMPDIR:-/tmp}/frame-closed.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
. "$native/release/literal_tools.sh"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
machine=${MAKOTO_FRAME_CLOSED:-$(literal_build frame_closed)}
cp "$image" "$work/image"
cp "$core" "$work/core"
"$reader" index "$work/image" > "$work/index"
"$reader" ranges "$work/image" "$work/core" > "$work/ranges"
echo '["_mk_crc64_xz_copy"]' > "$work/keys"
"$reader" code "$work/image" "$work/keys" > "$work/crc"
"$machine" verify "$work/image" "$work/core" "$work/index" "$work/ranges" "$work/crc" \
    "$native/core_axioms.lean.inc" > "$work/packet"
mkdir -p "$output"
output=$(CDPATH='' cd -- "$output" && pwd -P)
jq -erj '.[0]' "$work/packet" > "$output/ClosedFrame.lean"
literal_lean "$output" ClosedFrame plain >&2
jq -ec '.[1]' "$work/packet" > "$work/report"
"$machine" report "$work/report"
