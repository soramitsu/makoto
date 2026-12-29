#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/public_frame
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$temp"
reject() {
    if "$bin" "$@" >partial 2>err || [ -s partial ]; then
        echo "Unexpected acceptance: $*" >&2
        exit 1
    fi
    grep -qx 'invalid public frame observation' err
}
digest() {
    test "$(shasum -a 256 <"$1" | cut -d' ' -f1)" = "$2"
}

# First 165 words of the actual strings::encode export, covering both
# returns and the samples for all five physical mutation controls.
words="$here/../public_preflight/encoder.hex"
xxd -r -p "$words" >code
"$bin" decode code >decoded
"$bin" controls code >edits
digest decoded 4c36aa14eb062c067ab121abf57dfb350cc0becb50ab498ac5d1bd4d9cca6612
digest edits 18b3060d16e402248e5b364ff05fccc89863b0d383c781488ee8ffdc2c554a69
jq -e 'length == 165 and .[4][0] == ["set","sp",["stack",-96]] and
    .[42][0] == ["descriptor",1] and .[65][0] == ["branch",["<",["get",9],["get",19]]] and
    .[66][0] == ["zero",10,19] and .[162][-1] == ["set","sp",["stack",96]]' decoded >/dev/null
for index in 21 33 77 147 154; do
    sed "$((index+1))s/.*/00000000/" "$words" | xxd -r -p >changed
    reject controls changed
done
# 32-bit UDIV and MSUB require explicit width changes. Non-SP writeback
# must refuse if reached, even though such words can occur in dead code.
printf '2a09d31a4aa5131b1c6fbaa9' | xxd -r -p >narrow
"$bin" decode narrow >extra
jq -e '.[0][0][1][1][0] == "resize" and .[0][0][1][1][2] == 32 and
       .[1][1][2][0] == "resize" and .[1][1][2][2] == 64 and
       .[2] == [["unsupported"]]' extra >/dev/null

"$bin" tasks >tasks
digest tasks e744e3af9cea18bf628ee8bdf2a1b7c914b933742e894f733fe10f65fdd98ef9
jq -e 'length == 32 and (map(.[0])|unique|length) == 32' tasks >/dev/null
jq -c '.[] | [.[1],.[2],.[3],(.[3]>8),.[4]]' tasks >cases
while read -r row; do
    printf '%s' "$row" >case
    "$bin" partition case >plan
    jq -e --argjson p "$row" '
        .arguments == [["out","cap"],["schema","schema_length"],"src","align"] and
        ([.domain[]|select(.[0]=="drop")]|length) == (if $p[4] then 0 else 2 end) and
        ([.domain[]|select(.[0]=="sample")]|length) == (if $p[3] then 2 else 0 end) and
        (if $p[4] then (has("effects")|not)
         else .return == 0 and ([.effects[]|select(.[0]=="store")]|length) == $p[1] and
           ([.effects[]|select(.[0]=="copy")]|length) == (if $p[0] == 0 then 0 else 1 end)
         end)' plan >/dev/null
done <cases
digest plan 1715dd99b51f62f3c3ab7e9dfe2a3eb6dd5b9e89030e07c540f89c47493fdd61
for row in '[0,2,8,false,true]' '[128,1,8,false,true]' '[16384,2,8,false,true]' \
           '[65536,3,16,true,false]' '[0,1,8,true,false]' '[23,1,24,true,false]' \
           '[0,1,32,false,true]' '[0,1,8,false,0]' '[]'; do
    printf '%s' "$row" >bad
    reject partition bad
done
reject tasks code
reject decode bad
reject controls bad
echo 'Checked 32 frame partitions and 165 linked words. Rejected five stale controls, nine invalid partitions and three malformed requests.'

# Check source selection separately from the historical digest gate.
jq -n '
  {fns: ([{
    name:{module:"strings",name:"encode"}, public:true,
    params:(["RefMut","Ref","Ref","Value"]|map({mode:.})),
    body:([1,2,3]|map({kind:{Call:{callee:{Fn:.}}}}))
  }] + (["start","write_text","seal"]|map({name:{module:"encoder",name:.}})))}
' > core
test "$("$bin" abi core)" = "_makoto_13norito_string_7strings_encode"
reject reviewed core
for edit in '.fns[0].params[0].mode="Ref"' '.fns[0].public=false' '.fns[0].body|=reverse' \
            '.fns[0].body[1].kind.Call.callee.Fn=4' 'del(.fns[0].body[1])' '.fns+=[.fns[0]]'; do
    jq "$edit" core >bad
    reject abi bad
done
echo '[8,8,false]' >case
test "$("$bin" descriptor case)" = 1
for row in '[16,8,false]' '[-8,8,false]' '[4,8,false]' '[8,4,false]' '[0,8,true]'; do
    echo "$row" >bad
    reject descriptor bad
done
# The expected byte is bound before either operand is narrowed.
echo '[[128,2,8,false,false],[["store",3,1],["store",3,1],["copy",3,0]]]' >events
"$bin" refusal events >actions
jq -e '.[0]==["eq",["reg",0],0] and .[2][0:2]==["set","expected_octet"] and
       .[3]==["eq",["resize",["event",0,3],8],["resize","expected_octet",8]] and
       .[-1]==["eq",["event",2,3],"n"]' actions >/dev/null
for edit in '.[1][0][2]=8' 'del(.[1][2])' '.[1][1][0]="crc"' '.[0][4]=true' '.[1][2][1]=2'; do
    jq "$edit" events >bad
    reject refusal bad
done
echo 'Checked the public ABI, reviewed Core pin, immutable descriptors and refusal equations.'
