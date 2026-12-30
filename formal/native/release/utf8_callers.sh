#!/bin/sh
# Bind both linked string callers to the same validated UTF-8 archive.
set -eu
usage() { echo 'usage: utf8_callers.sh VALIDATOR_DIRECTORY OUTPUT_DIRECTORY'; }
case ${1:-} in -h|--help) usage; exit 0 ;; esac
[ "$#" = 2 ] && [ -n "$1" ] && [ -n "$2" ] || { usage >&2; exit 2; }
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
validator=$(CDPATH='' cd -- "$1" && pwd -P)
mkdir -p -- "$2"
out=$(CDPATH='' cd -- "$2" && pwd -P)
work=$(mktemp -d "$out/.utf8-callers.XXXXXXXX")
stage=
cleanup() {
    rm -rf "$work"
    if [ -n "$stage" ]; then rm -rf "$stage"; fi
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
observer=${MAKOTO_TAGGED_PATHS:-$(literal_build release/tagged_paths)}
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
calls=${MAKOTO_CHECKED_CALLS:-$(literal_build checked_calls)}

cp "$validator/utf8-result.json" "$work/public"
leaf=$("$observer" caller-dir "$work/public")
archive=$validator
if [ "$leaf" != . ]; then archive=$validator/$leaf; fi
cp "$archive/utf8-result.json" "$work/archived"
cp "$archive/inputs/image" "$archive/inputs/core" "$work/"
"$reader" ranges "$work/image" "$work/core" >"$work/ranges"
"$tables" select "$work/core" "$native/checked_calls/span.json" >"$work/selected"
"$calls" bind "$work/selected" >"$work/ids"
set -- "$work/ids" "$work/ranges" "$work/image" "$release/utf8_callers.lean.inc" \
       "$release/tagged_paths/string_edits.json" "$work/public" "$work/archived" "$work/core"
"$observer" caller-source "$@" >"$work/packet"
stage=$(mktemp -d "$out/proofs-XXXXXXXX")
jq -jr '.[0]' "$work/packet" >"$stage/Utf8Callers.lean"
paths=$stage:$archive:$archive/full-word:$archive/block:$archive/block/words:$formal/.lake/build/lib/lean
sh "$release/guard_observer/compile.sh" "$stage/Utf8Callers.lean" "$stage" "$paths"
"$observer" caller-result "$@" "$stage/Utf8Callers.lean" "$stage/Utf8Callers.olean" \
    "$archive" "${stage##*/}" >"$stage/utf8-callers.json"
cmp "$work/public" "$validator/utf8-result.json"
cmp "$work/archived" "$archive/utf8-result.json"
cmp "$work/image" "$archive/inputs/image"
cmp "$work/core" "$archive/inputs/core"
cp "$stage/utf8-callers.json" "$work/report"
mv "$work/report" "$out/utf8-callers.json"
stage=
