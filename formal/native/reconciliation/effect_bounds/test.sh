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

# A synthetic census exercises the release thresholds. The first four
# bodies revisit one site. Of 662 producer calls, 59 mention two formals.
# The body without narrowings must leave no operand row.
jq -c '
  def key($i): "a" + ((10000+$i)|tostring|.[1:]);
  def body($i):
    (if $i < 1842 then 8 else 7 end) as $v |
    ($v - (if $i < 4 then 1 else 0 end)) as $n |
    [key($i),{"finite":{},"name":"sample","parameters":
           [["datasize","zd","int(d)"],["position","zp","int(p)"]]},[],$n] as $meta |
    [$meta, [[],[],[],[],
          [["arg",0],(if $i == 0 then ["arg",1] else 1 end)] + [range(2;$v)],
          [],[$n,$n,true]]];
  ([range(0;2144) | body(.)] +
    [[["empty",{},[],0],[[],[],[],[],[],[],[0,0,true]]]] +
    [.[0][6:8][] | [[.[0],.[1],.[4],2],[.[2],.[3],[],[],.[5],.[6],[2,2,true]]]]) as $rows |
  [16850,[$rows[][0]],[range(0;662)|["id",.,key(if . < 59 then 0 else 1 end)]],
      [range(0;662)|["id",.]]], [$rows[][1]]
' "$here/bounds.json" > fixture
head -n 1 fixture > inputs
tail -n 1 fixture > terms
"$bin" audit inputs terms > complete
test "$(shasum -a 256 complete | cut -d' ' -f1)" = 759dd798d3b62eb2b6ce9239c026f8b1937f941d3e81b8548fcc3a9f6f7a5223
for change in \
    '.[0]-=1' \
    '.[1][8][3]-=1' \
    '.[1][0][2]=[1]' \
    '.[1][-1][0]="another"' \
    '.[2][0][2]="a0001"' \
    '.[2][59][2]="empty" | .[2][60][2]="a0000"'; do
    jq -c "$change" inputs > bad
    reject audit bad terms
done
for change in \
    '.[1:]' \
    '.[0][6][0]-=1' \
    '.[0][6][1]-=1' \
    '.[0][6][2]=false' \
    '.[0][4][0]=["unsupported"]' \
    '.[0][4]+=[0]' \
    '.[-1][5]+=.[-1][5]'; do
    jq -c "$change" terms > bad
    reject audit inputs bad
done
echo 'Matched the synthetic census of 16,850 sites and 16,854 visits and refused 13 changes.'
