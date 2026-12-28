#!/bin/sh
# Refusing the sixth allocation leaves a local node at initial SP - 776.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/ownership"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
# This trace is independent of Xcode, the linked image and the simulator.
jq -n '
    ("0002000000000000"+("0600000000000000"*2)+("00"*48)) as $node |
    (("00"*200)+$node+("00"*704)) as $stack |
    (("00"*24)+"3812000000000000") as $frame |
    {event:"call",pc:4660,target:8192,pointer:30064770296,sp:30064770096,link:4664,
     depth:3,saved:[range(11)|0],stack:$stack,initialized:("01"*976),
     heap:{"512":"636f6c6f7572"},allocations:6,output:"",flushes:0} as $call |
    {main:512,put:4096,node:8192,box:10000,store:11000,stubs:12240,
     code:{"4660":["bl",["0x2000"]],"8220":["bl",["0x3000"]]},
     failure:6,observed:6,pending:[],output:"",
     calls:[[10,6],[20,6],[30,1],[40,2],[50,4],[60,72]],
     granted:[[1,256],[2,512],[3,768],[4,1024],[5,1280]],
     events:[$call,["sp",8192,30064770064],
             ["store",8192,30064770064,$frame[:32]],["store",8196,30064770080,$frame[32:]],
             ($call + {event:"free",pc:8220,pointer:512,heap:{},target:8224,link:8224,depth:4,
                       sp:30064770064,saved:([30064770296]+[range(9)|0]+[30064770080]),
                       stack:($frame+$stack),initialized:("01"*1008)}),
             ["sp",8284,30064770096],
             ($call + {event:"return",pc:8288,target:4664,pointer:null,heap:{},depth:2})]}
' >local
"$bin" local >out
jq -e '. == [{allocation:null,call_pc:"0x1234",caller_free:null,depth:0,frame_bytes:32,
             frees:[2],helper:"node",key:2,previous:null,rest:null,released:[512],
             node_bytes:["0002000000000000"+("0600000000000000"*2)+("00"*48)],
             nodes:[[30064770296,512,6,0,0,0,0]],peak_bytes:32,stack_bytes:976}]' out >/dev/null
# Inactive option payload bytes are not interpreted.
jq '.events[0].stack |= (.[:464]+"ff"+.[466:]) |
    .events[4].stack |= (.[:528]+"ff"+.[530:]) |
    .events[6].stack |= (.[:464]+"ff"+.[466:])' local >padding
"$bin" padding >padded
jq -e '.[0].node_bytes[0][64:66]=="ff"' padded >/dev/null
refuse() {
    jq "$1" local >changed
    if "$bin" changed >result 2>diagnostic; then echo "accepted $1" >&2; exit 1; fi
    test ! -s result
    grep -Fq "$2" diagnostic || { cat diagnostic >&2; exit 1; }
}
refuse '.observed=5' 'incomplete drop run'
refuse '.granted[1][1]=256' 'unexpected allocation identities'
refuse '.events[0].initialized=("00"*976)' 'uninitialized unboxed node'
refuse '.events[0].heap["512"]="636f6c6f7573"' 'wrong vector allocation or payload'
refuse '.events[0].pointer+=8' 'wrong unboxed local'
refuse '.code["4660"][0]="b"' 'wrong destructor edge or frame'
refuse '.events[1][2]+=16' 'wrong stack effect at 0x2000'
refuse '.events[4].saved[1]=2' 'drop changed saved registers or caller stack'
refuse '.events[4].pointer=256' 'wrong free edge or owner'
refuse '.events[4].heap["256"]="11"' 'drop changed unrelated heap bytes'
refuse '.events[4].flushes=1' 'drop allocated or performed I/O'
refuse '.events[6].pc+=4' 'wrong destructor return'
refuse '.events+=.events[:1]' 'unexpected destructor observation'
echo "Checked local ownership, inactive bytes and 13 rejection cases"
