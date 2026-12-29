#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/primitive_sites
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"

reject() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "accepted $*" >&2
        exit 1
    fi
    grep -qx "invalid primitive sites" err
}

modes="$here/modes.json"
template="$here/InnerPrimitiveRows.lean.in"
jq -r '.[0],.[1]' "$modes" > base
jq -nc -f "$here/route.jq" > route
"$checker" route route base "$modes" > projection

# Three earlier families supply tickets for 24 IT reads and 12 scans.
jq -nc '
 def name($n): "zdecode_\([$n,28]|min)";
 def call($n): if $n<28 then 0 else ($n-28) end;
 def kind($n): if $n<19 or $n>=24 then "guarded" elif $n<21 then "builtin" else "replies" end;
 def ticket($n): if $n<19 then $n elif $n<21 then $n-19 elif $n<24 then $n-21 else $n-5 end;
 def mode($n): if $n<24 then "it" else "imm5" end;
 [[range(36) as $n | [name($n),call($n),$n,kind($n),ticket($n),mode($n)]],
  [["guarded","builtin","replies"][] as $family |
   [range(36) as $n | select(kind($n)==$family) |
     [name($n),call($n),$n,$n,mode($n),($n<24),([$n,28]|min)]]],
  [range(29) | name(.)]]' > tickets
"$checker" tickets tickets > selected
jq -c '[., [ .[] |
 if .[6]=="it" then
   ["T16","tag","execute",["setflags"],"let setflags : bool = not_bool(InITBlock());",
    "zt = zInITBlock(UNIT); zsetflags = not(zt);","",[],[]]
 else
   ["A64_DataProcFPSIMD","tag","execute",[],"","zLowestSetBit(zimm5);",
    "uint64_t zimm5",[[16,5]],[[0,0,"e2290"]]]
 end]]' selected > facts
"$checker" bind facts "$template" > output
head -1 output > groups
tail -n +2 output > module
jq -e 'length==29 and .zdecode_28[0]=="A64_DataProcFPSIMD"' groups >/dev/null

# Independent Lean rendering for all three preceding ticket families.
test "$(shasum -a 256 module|cut -d' ' -f1)" = 4bacce455c2a862545b9360bcc73326059c6e6a9e47ad5f1cd5ef440ebd0232e
for edit in \
    'walk(if .==["lit",29] then ["lit",30] else . end)' \
    'walk(if .==["reg","thumb"] then ["reg","nrw"] else . end)' \
    'walk(if .==["answer",4,0] then ["answer",3,0] else . end)' \
    'walk(if .==["slice",16,0,["arg",1]] then ["slice",8,0,["arg",1]] else . end)' \
    'walk(if .==["reg","pc"] then ["arg",0] else . end)' \
    '.[0][1][1][4]=["raise"] | .[0][1][2]=.[0][1][1]' \
    '.[0][2][1][1][2][1]=1'
do
    jq -c "$edit" route > changed
    reject route changed base "$modes"
done
for edit in '.[0][0][0]="other"' '.[1][0][0][5]=false' '.[1][0][0][6]=1'; do
    jq -c "$edit" tickets > changed
    reject tickets changed
done
for edit in \
    '.[1][0][3]=[]' \
    '.[1][0][4]="let setflags : bool = true;"' \
    '.[1][0][5]="zt = zInITBlock(UNIT); zsetflags = not(zother);"' \
    '.[1][24][0]="T16"' \
    '.[1][24][8][0][2]="e8"' \
    '.[1][24][7][0][0]=15'
do
    jq -c "$edit" facts > changed
    reject bind changed "$template"
done
echo 'Checked the complete T16 route, 36 primitive sites, three ticket families and sixteen rejections.'
