#!/bin/sh
# Differential fixtures retained from the streaming image. A production
# run always regenerates the tables from the exact linked image and Core.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
native=$(CDPATH='' cd "$here/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/frame-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
. "$native/release/literal_tools.sh"
case "$#" in
    0) machine=$(literal_build frame_trace) ;;
    1) machine=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1") ;;
    *) echo "usage: test.sh [frame_trace]" >&2; exit 2 ;;
esac
cd "$work"
cp "$here"/test/*.json .
reject() {
    status=0
    "$machine" "$@" > partial 2> diagnostic || status=$?
    test "$status" -eq 1 && test ! -s partial && test -s diagnostic
}
while read -r mode table links paths count controls; do
    "$machine" "$mode" "$table.json" "$links.json" > packet
    jq -e --arg mode "$mode" --argjson paths "$paths" --argjson words "$count" --argjson edits "$controls" \
        '.[-1] | .name=="frame::"+$mode and .exhaustive_paths==$paths and .reachable_words==$words and .mutation_checks==$edits' packet >/dev/null
    if [ "$mode" = write_header ]; then
        jq -erj '.[0]' packet > plain.lean
        jq -erj '.[1]' packet > padded.lean
    else
        jq -erj '.[0]' packet > "$mode.lean"
    fi
    jq '.digest="other"' "$table.json" > changed
    reject "$mode" changed "$links.json"
    jq --arg mode "$mode" '.entries["frame::"+$mode].code[0]=0' "$table.json" > changed
    reject "$mode" changed "$links.json"
    jq --arg mode "$mode" '.entries["frame::"+$mode].base+=4' "$table.json" > changed
    reject "$mode" changed "$links.json"
done <<'MODES'
write_header header linkage null 85 6
seal_frame writer crc 6 81 5
write_frame writer crc 7 95 5
open_frame stream crc 35 83 6
MODES
reject inspect_header stream.json crc.json
reject write_header header.json crc.json
reject write_frame writer.json linkage.json
shasum -a 256 -c <<'DIGESTS'
6939d3634c632f566af77d5c0b4fcd5d49df26f06c549990b1681a0ac51d2ef0  open_frame.lean
e26d3b3e63151c19b3a845a2ed182122f97d850bab39cbe80b87b68adeb04d89  padded.lean
093e01d8db622182bcc439dd2d96a3ab97155f10ae5f032fb7c0b7b72d9ed5ec  plain.lean
5d2d04c64d0f73af2c526507c0c350ab15fa84e320dd580665758d1e6e91d3a9  seal_frame.lean
45e303cbaf014f92a072f72f65abbc763f34e1154f2b5f60fc8254af5786b395  write_frame.lean
DIGESTS
