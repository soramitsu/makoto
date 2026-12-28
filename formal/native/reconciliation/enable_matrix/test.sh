#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    checker="$work/target/debug/enable_matrix"
else
    checker=$1
fi
cd "$work"
reject() {
    if "$checker" "$@" >bad 2>reason || [ -s bad ]; then
        echo "accepted changed $1" >&2
        exit 1
    fi
    grep -qx 'invalid SVE graph, EL3 observation or driver ABI' reason
}
digest() {
    shasum -a 256 "$1" | cut -d' ' -f1
}
names="$here/selectors.json"
template="$here/EnableRows.lean.in"
jq -c --slurpfile names "$names" -f "$here/graph.jq" "$here/fields.json" >graph
"$checker" table graph "$names" "$template" >table
test "$(digest table)" = 6360965d5664b60bec8962793a2c4bf96d46355e790b932c9c29dcc0e59cc27c
while read -r edit; do
    jq -c "$edit" graph > changed
    reject table changed "$names" "$template"
done < "$here/edits.txt"
"$checker" cases >cases
test "$(digest cases)" = 984bdd9991ad6be94229715db74db110433ed5abf66d22a92f43cfa9f41256e4
jq -cn '[range(24) | . as $i |
    [["undefined",0],["normal",0],["sve",3],["sme",3],["fp",3]][$i%5]]' >responses
"$checker" observations responses >rows
test "$(digest rows)" = d0fdb69e183aad42aa970342d00a2dd25cf1e3d771b5305906952756f29b9ff7
for edit in '.[1][1]=3' '.[2][1]=0' '.[3][0]="unknown"' 'del(.[0])'; do
    jq -c "$edit" responses > changed
    reject observations changed
done
printf 'observed ABI' >abi
printf 'reset ABI' >reset
"$checker" harness "$here/driver.in" abi reset "$here/el3.c.in" >driver
test "$(digest driver)" = 9c49b3f28098438c34596fce577d3544d78ab4baa0e4b93316d7ecf3e1f80768
for name in z_EDSCR zHaveSME zbits zCPTR_EL3 kind_zexception CREATE; do
    sed "/$name/d" "$here/driver.in" > changed
    reject harness changed abi reset "$here/el3.c.in"
done
echo "Matched both 173-node graphs, EL3 harness and 24 observations"
