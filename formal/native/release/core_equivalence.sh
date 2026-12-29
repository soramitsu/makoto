#!/bin/sh
# Compare two proof-bound Core files and their retained Mach-O entry tables.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
usage() {
    echo "usage: $0 REFERENCE_IMAGE REFERENCE_CORE IMAGE CORE OUT"
    exit "$1"
}
case ${1-} in -h|--help) usage 0 ;; esac
[ "$#" -eq 5 ] || usage 2 >&2
work=$(mktemp -d "${TMPDIR:-/tmp}/core-transfer.XXXXXXXX")
pending=
trap 'rm -rf "$work"; if [ -n "$pending" ]; then rm -f "$pending"; fi' EXIT
trap 'exit 1' HUP INT TERM
# Compare canonical object keys while hashing the original, unmodified files.
# Refuse jq builds that would round a typed integer in the sort pass.
[ "$(printf 9007199254740993 | jq -acS .)" = 9007199254740993 ] || {
    echo "Core comparison requires jq with exact integer literals" >&2
    exit 1
}
cp "$1" "$work/original"
cp "$2" "$work/before"
cp "$3" "$work/candidate"
cp "$4" "$work/after"
for doc in before after; do
    jq -acS . "$work/$doc" > "$work/$doc.sorted"
done
for pkg in core_tables image; do
    mkdir "$work/$pkg"
    cp -R "$here/../$pkg/Kamotsu.toml" "$here/../$pkg/src" "$work/$pkg/"
    "${KAMOTSU:-kamotsu}" --package "$work/$pkg" build >&2
done
"$work/core_tables/target/debug/core_tables" compare "$work/before.sorted" "$work/after.sorted" > "$work/core.json"
"$work/image/target/debug/image" linked "$work/original" "$work/before" \
    "$work/candidate" "$work/after" > "$work/links.json"
# The comparator established equality of the sorted function tables. Bind
# that table too, so a repeated JSON key cannot select different pointers
# during key sorting and during the raw-file pass.
"$work/image/target/debug/image" entries "$work/original" "$work/before.sorted" > "$work/entries.json"
jq -e --slurpfile entries "$work/entries.json" \
    '.linked_core_entries == ($entries[0] | length)' "$work/links.json" >/dev/null
pending=$(mktemp "$(dirname "$5")/transfer.XXXXXXXX")
jq -aseS 'add + {claim:"the same executable code, data, bindings, ABI, Core functions, specifications and diagnostic spans; previously established native properties retain their original domains"}' \
    "$work/core.json" "$work/links.json" > "$pending"
count=$(jq -er .linked_core_entries "$pending")
[ ! -d "$5" ] || exit 1
mv -f "$pending" "$5"
pending=
echo "$count identical linked Core entries"
