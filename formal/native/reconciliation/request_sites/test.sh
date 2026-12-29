#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/request_sites
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
jq -cnf "$here/corpus.jq" > corpus
"$checker" select corpus > selected
# Synthetic producer expressions are numeric literals. Every other call
# exercises the same selection and ordering as the actual packet.
jq -c 'map(.[0:5]+[.[5]|map(["num",tonumber])])' selected > requests
test "$(shasum -a 256 requests | cut -d' ' -f1)" = 818c88319ae44640817564e8351d3b2b16dcabd8759428d38ccf8cd7cd1a02dc
jq -c 'reduce .[][5][] as $term ([]; if index([$term]) then . else .+[$term] end)' requests > keys
jq -r 'to_entries[] | "def e\(.key) : Expr := .num (\(.value[1]))"' keys > defs
jq -cs . requests keys > records
"$checker" render records defs "$here/RequestRows.lean.in" > result
head -n 1 result | jq -e '. == {decoders:86,counts:{CheckMOPSEnabled:40,AdvSIMDExpandImm:27,
    DecodeBitMasks:11,AArch64_CheckSystemAccess:8,AArch64_SystemAccessTrap:2}}' >/dev/null
tail -n +2 result > RequestRows.lean
test "$(shasum -a 256 RequestRows.lean | cut -d' ' -f1)" = c82127dfba82ffeba1d9bca3076f462c7ef1ee35517e622712f6fc32b3c80205

reject() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "accepted changed $1" >&2
        exit 1
    fi
    grep -qx 'invalid request sites' err
}
while read -r edit; do
    jq -c "$edit" corpus > changed
    reject select changed
done < "$here/edits.txt"
# A duplicate zero-argument request leaves the total argument count intact.
jq -c '.[6][1] += [.[6][1][1]]' corpus > changed
reject select changed
for edit in '.[0][0][0]="bad name"' '.[0][0]=.[0][1]' '.[1]|=.[1:]' '.[1]+=[.[1][0]]'; do
    jq -c "$edit" records > changed
    reject render changed defs "$here/RequestRows.lean.in"
done
echo 'Matched 88 requests across 86 decoders, all 196 arguments and the Lean source. Rejected 28 changes.'
