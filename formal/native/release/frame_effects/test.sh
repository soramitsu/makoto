#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/frame_effects
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$temp"
reject() {
    if "$bin" "$@" >partial 2>err || [ -s partial ]; then
        echo "Unexpected acceptance: $*" >&2
        exit 1
    fi
    grep -qx 'invalid release frame effects' err
}
digest() {
    test "$(shasum -a 256 <"$1" | cut -d' ' -f1)" = "$2"
}

# Two actual stores from the linked typed benchmark, followed by a
# negative immediate, two unpredictable writebacks and a regular RET.
printf '036822f82815003828f51f38e817003808150038c0035fd6'|xxd -r -p >body
"$bin" decode body >stores
jq -e '.[0] == [["write",["+",["get",0,true],["get",2]],8,["get",3]]] and
    .[1][0] == ["write",["get",9],1,["resize",["get",8],8]] and
    .[1][1] == ["put",9,["+",["get",9],1]] and .[2][1][2][2] == -1 and
    .[3][0][0] == "reject" and .[4][0][0] == "reject" and .[5] == null' stores >/dev/null
"$bin" bad-alignment >direct
"$bin" short >short
digest direct 26ebdf9f91bfd3328c1a01dc779b88a9511f22544da456f0e38d5ad864896727
digest short c687cae97d6f965f8d150199bdefd6378ca7e3f8127b32f59ae022751544cce0
"$bin" project "$here/empty.json" >empty
"$bin" project "$here/padded.json" >padded
digest empty f844fe1ebb7db634506b54fa57b636dec456c14109093dfc21d59dca3e328595
digest padded 9ba8e0778fbcdcc123bcd626c2850879d2c8ee957cdd6f6fa12b46b805d658ec
for edit in '.[0]=0' '.[0]=4' '.[1]=false' '.[2]=false' \
    '.[3][0][2]=2' '.[3][1][0]="crc"' '.[3][3][1]=3' '.[3][4][0]="zero"' \
    '.[3][6][1]=0' '.[3][8][1]=40' '.[3][11][2]=15' '.[3][11][3]=0' \
    'del(.[3][15])' '.[3]+=[["zero",2]]' '.[3][15][1]=3' '.[3][16][2]=10' \
    '.[3][16][0]="crc"' 'del(.[3][16])'; do
    jq "$edit" "$here/padded.json" >bad
    reject project bad
done
# Valid stores can arrive in another order. Their symbolic equality
# obligations must follow the changed event positions.
jq '.[3] = (.[3][0:5] + (.[3][5:] | reverse))' "$here/padded.json" >permuted
"$bin" project permuted >reordered
jq -e '[.[] | select(.[0]=="eq" and .[2][0]?=="at" and .[2][1]=="header") | .[2][2]] |
       (length==40 and .[0]==31 and sort==[range(40)])' reordered >/dev/null
printf 'bad' >bad
reject decode bad
reject short body
reject project bad
echo 'Matched two returns and two complete frame plans. Checked reordered stores and rejected 21 invalid inputs.'
