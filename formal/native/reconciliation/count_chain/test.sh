#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    checker=$work/target/debug/count_chain
else
    checker=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
for mode in chain effects; do
    jq -cn --arg mode "$mode" -f "$here/fixture.jq" >"$mode"
done
"$checker" effects effects "$here/InnerRows.lean.in" >sites
"$checker" chain chain "$here/ChainRows.lean.in" >groups
# Complete outputs of the independent effect and composition generators.
test "$(shasum -a 256 sites | cut -d' ' -f1)" = 6568f534e5bd859b0624ce0e4d5f8dd09ed8c31df1b54e95b6d29d62af09ca60
test "$(shasum -a 256 groups | cut -d' ' -f1)" = 77936316587f1e0c48c7052d81eca0ed123d7e5f580714db9f868c025008ee75
while read -r edit; do
    jq -c "$edit" chain >changed
    if "$checker" chain changed "$here/ChainRows.lean.in" >out 2>error || [ -s out ]; then
        echo "accepted $edit" >&2
        exit 1
    fi
    grep -qx 'invalid count family or site binding' error
done < "$here/edits.txt"
echo "Matched 64 count families, 176 sites and 20 count tables. Rejected 23 changes."
