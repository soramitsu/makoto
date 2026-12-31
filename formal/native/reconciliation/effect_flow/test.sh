#!/bin/sh
# Digests from the independent graph projector and Lean writer.
# The pinned ARM input packet is exercised separately by effect_graph.sh.
set -eu
KAMOTSU=${KAMOTSU:-kamotsu}
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "$KAMOTSU" --package "$tmp" build >&2
    bin=$tmp/target/debug/effect_flow
else
    bin=$1
fi
cd "$tmp"
reject() {
    if "$bin" "$@" > out 2>err || [ -s out ]; then
        echo "Unexpected acceptance of $*" >&2
        exit 1
    fi
    test -s err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
samples=$here/samples.json
"$bin" project "$samples" > projection
matches projection 4f2687618d7cc2ede113542763e1841c7331cfe8d886e2cda79643feca35c63b
jq -cs '.[0][2] as $targets | .[1] as $projection | [$projection[0],
  [range(0; $targets|length) as $i | [$targets[$i][0], $projection[1][$i]]]]' \
  "$samples" projection > pairs
"$bin" rows pairs "$here/Rows.lean.in" > source
matches source b7048c189b0f39d53eef4cc518b3423d11ce853e98e8fbae2003a1cc3c9e9e02
for edit in \
    '.[2][1][3][0][1]="zB"' \
    '.[2][1][3]=[["goto","missing"]]' \
    '.[2][1][3]=[["label","x"],["goto","x"]]' \
    '.[2][1][3]=[["label","x"],["label","x"],["return",["unit"]]]' \
    '.[2][1][3]=[["assign","have_exception",["var","false"],false]]' \
    '.[2][1][2][0][1]="Checked" | .[2][1][3][0][1]="zChecked"' \
    '.[2][1][2][0][1]="1invalid"' \
    '.[2][1][2]=[["call","throw",[]]]'; do
    jq -c "$edit" "$samples" > bad
    reject project bad
done
for edit in '.[0][1][0][0][2]=999' '.[1][0][1]=999' '.[1][0][0]="a\"b"'; do
    jq -c "$edit" pairs > bad
    reject rows bad "$here/Rows.lean.in"
done
echo '{"d":[0,15],"imm":[0]}' > domain
test "$("$bin" guards domain)" = '[[["==",["var","imm"],["lit","0"]],true]]'
# Raw and normalized value/action terms, conversions, masks, active
# guards and occurrence coverage from the independent symbolic reader.
"$bin" terms-s "$here/terms-s.json" > sail
"$bin" terms-c "$here/terms-c.json" > generated
matches sail 8205e27ac47db98768b60e8fe85c62b4488fe42c4b8aff39136dc29798325a78
matches generated 000b6da2d3cbdbb7170326df6c344de12bce4a844c5910bd62ad5344f17acf49
jq -es '.[0][:4] | map(.[1])' sail > source-values
jq -es '.[0][:4] | map(.[1])' generated > generated-values
cmp source-values generated-values
jq -e '.[4][6]==[3,3,true] and .[4][5][1][0]==1 and .[6][6]==[2,1,false]' generated >/dev/null
for edit in \
    '.[2][0][1][2][4][1]="2"' \
    '.[2][0][1][2][6][1][1]="i"' \
    '.[2][1][1][0][2][1][1]="free"' \
    '.[2][3][1][1][1][1][0]="<="' \
    '.[2][3][1][1][2][0][2][2][1]="2"' \
    '.[2][4][1][0][2][1][0]="0b0"' \
    '.[2][6][1] |= [["assign","d",["lit","15"],false]]+.' \
    '.[2][6][0].finite.d=[0]'; do
    jq -c "$edit" "$here/terms-s.json" > bad
    reject terms-s bad
done
for edit in \
    '.[2][0][1][8][2][2][1]="2"' \
    '.[2][0][1][9][1]="other"' \
    '.[2][0][1][5][1]="zb"' \
    '.[2][2][1][1][2]=["call","zAction",[]]' \
    '.[2][3][1][3][2][0][2][2][0][2][1][1]="zelements"' \
    '.[2][4][1][1][2][1][1][1]="CONVERT_OF:mach_int:mach_int"' \
    '.[2][5][1][0][2][2][1]="0xffffffffffffffff"' \
    '.[2][5][1][1][1][2][2][1]="65"' \
    '.[2][5][1][1][1][2][0][1]="zdst"' \
    '.[2][6][1][0][1]="missing"'; do
    jq -c "$edit" "$here/terms-c.json" > bad
    reject terms-c bad
done
echo 'Execution graphs, symbolic values, cast visits, guards, Lean rows and refusals passed.'
