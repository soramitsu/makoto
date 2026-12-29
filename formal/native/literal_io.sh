#!/bin/sh
# Prove the public formatter, parser or private cache entry against a linked image.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() { echo 'usage: literal_io.sh IMAGE CORE --output DIR --entry parse|format|cache'; }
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
    parse|format) module=LiteralCandidate; theorem=literalCase ;;
    cache) module=LiteralCache; theorem=cacheEquivalent ;;
    *) invalid ;;
esac
work=$(mktemp -d "${TMPDIR:-/tmp}/literal-io.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
. "$native/release/literal_tools.sh"

literal_prepare
literal_run "$entry" > "$work/packet"
jq -ec '.[1]' "$work/packet" > "$work/report"
renderer=${MAKOTO_FRAME_OBLIGATIONS:-$(literal_build frame_obligations)}
mkdir -p "$output"
output=$(CDPATH='' cd -- "$output" && pwd -P)
case "$entry" in
    parse) literal_audit "$output/tag" FramePadding ;;
    format) literal_audit "$output" SliceDistance ;;
esac
frame_theorem "$output" "$module" "$theorem" 0 >&2
"$machine" report "$work/report"
