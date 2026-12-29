#!/bin/sh
# Compare with the archived reader's interval trees and diagnostic labels.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/effect_bounds
else
    bin=$1
fi
cd "$tmp"
reject() {
    if "$bin" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid conversion' err
}
test "$("$bin" inventory "$here/inventory.json")" = 3
for change in \
    '.[0] |= .[1:]' \
    '.[0]+=[.[0][1]]' \
    '.[0][1] |= sub("BS : 3"; "BS : 4")'; do
    jq -c "$change" "$here/inventory.json" > bad
    reject inventory bad
done
"$bin" bounds "$here/bounds.json" > result
test "$(shasum -a 256 result | cut -d' ' -f1)" = 16daebf04a1ab599cdd00ae9a4e519a9220c25c304464b9a7672f1c056b892e7
jq -e '(.operands | length)==8 and (.patterns | length)==32 and
       (.controls | length)==2 and (.missing | length)==21' result > /dev/null

# Stored body mismatch, invalid REV recurrences, missing predecessor
# guards, invalid row/visit identities and malformed table joins.
for change in \
    '.[0][2][4]=[]' \
    '.[0][4][2][0][4]=-1' \
    '.[0][4][2][0][5][1]=1' \
    '.[0][4][2][0][6][0][7][2][2]=7' \
    '.[0][4][2][0][6][0][5][0][2][1]=9' \
    '.[0][6][6]=[]' \
    '.[0][7][6][0][0]=0' \
    '.[0][6][6][0][0]=2' \
    '.[0][7][6][0][1][0][0]=">"' \
    '.[0][6][6]+=.[0][6][6]' \
    '.[0][1][0]=.[0][0][0]' \
    '.[0][0][5][0][1]=5' \
    '.[0][2][5][0][1]=9' \
    '.[1] |= .[1:]' \
    '.[2][0]=[]'; do
    jq -c "$change" "$here/bounds.json" > bad
    reject bounds bad
done
echo 'Matched 75 visits, 32 interval trees, 21 open labels, two guard controls and 18 refusals.'
