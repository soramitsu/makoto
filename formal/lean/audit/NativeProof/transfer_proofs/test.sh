#!/bin/sh
# The reference hashes were computed by the independent Python emitters.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/transfer_proofs
else
    bin=$1
fi
cd "$work"
reject() {
    if "$bin" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected transfer acceptance" >&2
        exit 1
    fi
    grep -q 'invalid transfer control or template' err
}
# The fields carry 192-bit naturals. Insert one beyond jq's exact range.
jq -cn '
    [range(36) | []] | .[0]=[["A",13,8192,48],["A",28,4096,384]]
    | .[9]=[["F",13,8192,48]] | .[35]=[["F",28,4096,384]] |
    . as $events |
    [range(18) |
        . as $i |
        (if .==13 then 10 elif .==14 then 22 else 23 end) as $call |
        ["T",$call,0,5,17,24,23,["wide"],[1]] as $t |
        ["F",36,0,1,4096,384,8] as $f |
        if .<9 then [$events,[$t],[$t|.[6]=$i]]
        elif .<13 then [$events,[$f],[$f|.[4]=$i]]
        else [$events,null,[$t,$t|.[4]=$i]] end]' |
    sed 's/"wide"/340282366920938463463374607431768211456/g' > changes
jq -cn '[range(3) | . as $layout |
    [[range(35) | . as $n | [range(if .<10 then 2 else 1 end) |
        [$layout,.,$n,2,24,[0],[1]]]],
     [range(36) | . as $n | [range(if .<14 then 2 else 1 end) |
        [.,1,$n,9,1]]]]]' > samples

cases=$here/Rejections.lean.in
capture=$here/Observation.lean.in
"$bin" cases changes "$cases" > out
test "$(shasum -a 256 out | cut -d' ' -f1)" = 92a3da6a263c949f3e2dff46f1dbc4d31355b44f67d7a829b0f318b62cad0074
"$bin" capture samples "$capture" > out
test "$(shasum -a 256 out | cut -d' ' -f1)" = 1436ac3bf0129d992e3dbd55c3b89a10a1d01dff4a825aedf5628d477554b14b
for edit in 'del(.[0])' '.[0][1]=null' '.[0][2]=.[0][1]' '.[0][1]=[]' '.[0][2][0][0]="S"' \
            '.[15][1]=[]' '.[14][0][0]=[]' '.[13][2][0][4]=8192'; do
    jq -c "$edit" changes > bad
    reject cases bad "$cases"
done
for edit in 'del(.[2])' 'del(.[0][1][0])' '.[0][0][0][0][5]=[-1]' '.[0][1][0]=[]'; do
    jq -c "$edit" samples > bad
    reject capture bad "$capture"
done
reject cases changes "$capture"
reject capture samples "$cases"
echo "Matched transfer and release modules for three layouts and all 18 controls"
