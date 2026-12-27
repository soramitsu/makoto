#!/bin/sh
# Scan only the ARM64 functions bound to the retained Core entry table.
set -eu
[ "$#" = 2 ] || { echo "usage: $0 IMAGE CORE" >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/tail-goals.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
# Preserve typed integers through key sorting and use one consistent Core
# document for the ABI map and all four source argument derivations.
[ "$(printf 9007199254740993 | jq -acS .)" = 9007199254740993 ] || {
    echo "Tail goal generation requires jq with exact integer literals" >&2
    exit 1
}
cp "$1" "$tmp/linked"
jq -caS . "$2" > "$tmp/core"
for package in image tail_goals; do
    mkdir "$tmp/$package"
    cp -R "$here/../$package/src" "$here/../$package/Kamotsu.toml" "$tmp/$package/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/$package" build >&2
done
reader=$tmp/image/target/debug/image
"$reader" index "$tmp/linked" > "$tmp/layout"
"$reader" entries "$tmp/linked" "$tmp/core" > "$tmp/entries"
jq -cn --slurpfile layout "$tmp/layout" --slurpfile entries "$tmp/entries" '
    ($layout[0].functions | map({key:(.[0]|tostring), value:.[1:]}) | from_entries) as $ranges |
    [$entries[0][] | . as [$id,$pc] |
      [$id, $pc] + $ranges[$pc|tostring]]' > "$tmp/rows"
"$tmp/tail_goals/target/debug/tail_goals" "$tmp/linked" "$tmp/core" "$tmp/rows"
