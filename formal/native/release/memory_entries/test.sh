#!/bin/sh
# Reconstruct a signed observation with packed bodies at non-virtual offsets.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/memory-entries.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    entries=$tmp/target/debug/memory_entries
elif [ "$#" = 1 ]; then
    entries=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
else
    exit 2
fi
cd "$tmp"
reject() {
    if "$entries" "$@" >partial 2>err || [ -s partial ]; then
        echo "accepted or emitted partial evidence for $*" >&2
        exit 1
    fi
    grep -q 'invalid linked memory evidence' err
}
for args in '' '--image x' '--image x --core y' '--out z --core y --image x --replay'; do
    # shellcheck disable=SC2086
    if sh "$here/../memory_domains.sh" $args >partial 2>err; then
        exit 1
    else
        [ "$?" = 2 ] && [ ! -s partial ] && grep -q '^usage:' err || exit 1
    fi
done
fixture=$here/../copy_paths/fixture/memory.json
jq -r '.[1][][2]' "$fixture" | xxd -r -p >image
jq '.[1]|map(.[0])|to_entries|map({key:.value,value:.key})|from_entries
    + {"sha2::compress":8,"sha512::compress":9}' "$fixture" >ids
jq '.[1] as $r | reduce range(8) as $i ([]; .+[
    [$i,$r[$i][1],($r[:$i]|map(.[2]|length)|add//0)/2,($r[$i][2]|length)/2]
    ]) + [[8,4,0,4],[9,8,4,4]]' "$fixture" >ranges
jq '{fns:(.[1]|map(.[0]))}' "$fixture" >core
jq '{imports:([[20,"_unused"]] + .[0])}' "$fixture" >links
jq '[[],[],.[1][0][3][0],[],[]]' "$fixture" >payload.zero
jq '[[],[],.[1][0][3][1],[],[]]' "$fixture" >payload.positive
jq '{seen:.[1][1][3]}' "$fixture" >observed
jq '.[1][3][3]' "$fixture" >sha2.clear
jq '.[1][4][3]' "$fixture" >sha2.zero
jq '.[1][5][3]' "$fixture" >sha512.clear
jq '.[1][6][3]' "$fixture" >sha512.zero
"$entries" claims >claims
jq -e --slurpfile f "$fixture" '. == $f[0]' claims >/dev/null
sha() {
    "$entries" "$1-clear" | jq -e --arg name "$1::clear_tail" '. == $name' >/dev/null
    "$entries" "$1-meta" >metadata
    jq -e --slurpfile f "$fixture" ". == {compress:$2,start:\$f[0][1][$3][1],width:$4,site:null}" metadata >/dev/null
    "$entries" "$1-body" >body
    jq -r ".[1][$3][2]" "$fixture" | xxd -r -p | cmp - body
}
sha sha2 4 4 64
sha sha512 8 6 128

echo '["a","b"]' >widths
printf 'c' >partition
echo '["d"]' >guards
echo '[[],["e"]]' >span.bulk
echo '[[],["f"]]' >text.bulk
printf 'g' >container
"$entries" field | jq -e '. == ["c","a","b","d"]' >/dev/null
"$entries" bulk | jq -e '. == ["a","b","e","f","g"]' >/dev/null
echo '{"sites":[1,2]}' >report
"$entries" receipt >response
head -n1 response | grep -Fx 'Verified memory import domains: 2' >/dev/null
sed '1d' response | jq -e '. == {"sites":[1,2]}' >/dev/null
changed() {
    cp "$1" original
    jq "$2" original >"$1"
    reject "$3"
    mv original "$1"
}
changed payload.positive '.[0:4]' claims
changed sha2.clear '.=128' claims
changed sha512.clear '.=64' claims
changed links '.imports|=reverse' claims
changed ranges '.[2][2]=999999' claims
changed ranges '.[4][3]-=1' sha2-body
changed ids 'del(."sha512::compress")' sha512-meta
changed core '.fns=[]' sha2-clear
changed span.bulk '.=[]' bulk
changed report 'del(.sites)' receipt
echo 'Matched eight linked memory observations, both SHA widths and supporting lemma order'
