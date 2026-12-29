#!/bin/sh
# Scan only the ARM64 functions bound to the retained Core entry table.
set -eu
[ "$#" = 2 ] || { echo "usage: $0 IMAGE CORE" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/length-loops.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$1" "$tmp/linked"
cp "$2" "$tmp/core"
for package in image length_loops; do
    mkdir "$tmp/$package"
    cp -R "$here/../$package/src" "$here/../$package/Kamotsu.toml" "$tmp/$package/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$package" build >&2
done
reader=$tmp/image/target/debug/image
"$reader" index "$tmp/linked" > "$tmp/layout"
"$reader" entries "$tmp/linked" "$tmp/core" > "$tmp/entries"
jq -cn --slurpfile core "$tmp/core" --slurpfile layout "$tmp/layout" --slurpfile entries "$tmp/entries" '
    ($layout[0].functions | map({key:(.[0]|tostring), value:.[1:]}) | from_entries) as $ranges |
    [$entries[0][] | . as [$id,$pc] | $core[0].fns[$id].name |
      [(.module + "::" + .name), $pc] + $ranges[$pc|tostring]]' > "$tmp/rows"
"$tmp/length_loops/target/debug/length_loops" "$tmp/linked" "$tmp/rows" "$here/length_loop_claim.lean.inc"
