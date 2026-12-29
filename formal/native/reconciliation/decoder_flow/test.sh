#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/decoder_flow
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
"$checker" tables
"$checker" batch "$here/cases.json" > result
test "$(shasum -a256 result | cut -d' ' -f1)" = 1e4f92a362b75f32ad5aa2bdc9e6e3b8a98c58e217426fe18b25799d0f0dfa8c
reject() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "accepted changed $1" >&2
        exit 1
    fi
    grep -qx 'invalid decoder flow' err
}
reject audit "$here/cases.json"
while read -r edit; do
    jq -c "$edit" "$here/cases.json" > changed
    reject batch changed
done < "$here/edits.txt"
echo 'Matched forward paths in 12 decoders, including six edge controls. Rejected 31 changes and incomplete coverage.'
if [ "${FLOW_SCALE:-0}" = 1 ]; then
    jq -c -f "$here/population.jq" "$here/cases.json" > population
    "$checker" audit population > result
    test "$(shasum -a256 result | cut -d' ' -f1)" = 255e8f09b3c3e627a02243db78978b3ec7eb8ef70c75ec0dff67d63b80a48ff2
    echo 'Matched 3909 decoder reports, 18716 event rows and all node digests.'
fi
