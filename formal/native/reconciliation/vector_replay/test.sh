#!/bin/sh
# Exercise all selector, group and trace counts without the production archive.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/vector_replay
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
plan="$here/profile.json"
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid vector selection' err
}

jq -nc '[[range(3420) | [.+1, .%558+1]], [range(561) |
    {tag:(.+1),k:"op",inner:"loop",execute:(if .%2==0 then "v" else "v_element_k" end)}]]' > sites
jq -nc '[[range(1;97)|{word:.,tag:.}], [range(2342;2354)]]' > choices
"$bin" select "$plan" sites > issued
head -n1 issued | jq -c '.[2]' > rows
"$bin" classify "$plan" rows choices > hardware
jq -e 'length==3420 and .[1]==[2,2,"op",1,1] and .[2341][4]==2 and .[3419][4]==0' hardware >/dev/null
jq -c 'map([.[0],.[1],(.[0]<=2341),(if .[0]>=2318 and .[0]<=2341 then "bf16" else null end)])' \
    hardware > selectors
size=$(wc -c < selectors)
{
    awk -v mode=groups -v size="$size" -f "$here/fixture.awk" | xxd -r -p
    cat selectors
    awk -v mode=frames -f "$here/fixture.awk" | xxd -r -p | cat
} > observations
"$bin" prepare "$plan" hardware observations > frames
head -n1 frames | jq -e '.[1]|length==2341' >/dev/null
jq -cn --slurpfile plan "$plan" '[{combined:1,policy:2,formals:3,observer:4,
    links:[5,6],objects:[7,8],coverage:{accepted:2341}},
    ($plan[0].oracles|map({key:.,value:("a"*64)})|from_entries)]' > parents
jq -r '.counts[]|@tsv' "$plan" | awk -f "$here/fixture.awk" | xxd -r -p | cat > traces
"$bin" receipt "$plan" traces parents > receipt
head -n1 receipt | jq -e '.[0].total=={programs:7825,instructions:2530890,observations:2538715}
    and (.[1]|length)==7825 and (.[1][-1]|.[1]+.[2])==10154860' >/dev/null
matches issued e14a44201f2519114fabad8009ee9560809adfc6ff6f564b9184bff7bab3accd
matches hardware f9e291c83556c9be94b79a6702d867a01ca752e8e0cfa3a4488fecaa49c3cca5
matches frames 9fd04e78c863c80437424da1fb2a6d97899f044dd02c611106eeb756499734d0
matches receipt e1a733d98722482415b8ae52e00dd7d14592159babc54f2cf96fcdf69a3d2fb7
echo 'Matched 3,420 selectors, ten input groups, 7,825 programs and 2,538,715 observations.'

for edit in '.[0][0][0]=4294967296' '.[0][0][1]=0' '.[0][0]=.[0][1]' \
            '.[1][0].tag=2' 'del(.[1][0])' 'del(.[0][0])'; do
    jq -c "$edit" sites > bad
    reject select "$plan" bad
done
for edit in 'del(.[0][0])' 'del(.[1][0])' '.[0][0].tag=123' '.[0][1]=.[0][0]' \
            '.[1][0]=1' '.[1]|=reverse'; do
    jq -c "$edit" choices > bad
    reject classify "$plan" rows bad
done
jq -c '.[0][1]=2' hardware > bad
reject prepare "$plan" bad observations
head -c 7 observations > bad
reject prepare "$plan" hardware bad
dd if=observations of=bad bs=$(($(wc -c < observations)-1)) count=1 2>/dev/null
reject prepare "$plan" hardware bad
{ cat observations; printf x; } > bad
reject prepare "$plan" hardware bad
cp observations bad
printf '\377' | dd of=bad bs=1 seek=$((size+136)) conv=notrunc 2>/dev/null
reject prepare "$plan" hardware bad

jq -c '.[1].concrete_vector_extra="00"' parents > bad
reject receipt "$plan" traces bad
for pos in 0 1 66 68; do
    cp traces bad
    printf '\377' | dd of=bad bs=1 seek="$pos" conv=notrunc 2>/dev/null
    reject receipt "$plan" bad parents
done
dd if=traces of=bad bs=10663484 count=1 2>/dev/null
reject receipt "$plan" bad parents
{ cat traces; printf x; } > bad
reject receipt "$plan" bad parents
{ cat "$plan"; printf '\n'; } > bad
reject select bad sites
echo 'Rejected 25 changes to the profile, dispatch, forms, observations, parents and traces.'
