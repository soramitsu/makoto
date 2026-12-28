#!/bin/sh
# Golden Lean bytes for a synthetic text section and repeated captures.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/history_audit"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
# Six external calls and two recursive calls in the helpers. Positive
# and negative PC-relative displacements include a call at entry+0xa4.
xxd -r >image <<'HEX'
00000040: 3000 0094
000000a4: 2200 0094
000000c8: 0e00 0094
00000118: 0500 0094
00000140: f0ff ff97
00000200: cbff ff97
00000280: a0ff ff97
000002fc: 8cff ff97
0000043f: 00
HEX
cat >layout <<'JSON'
{"entry":4096,"box":4352,"node":4396,"end":4496,"free":[2048],
 "text":{"addr":4096,"offset":0,"size":1024},
 "stubs":{"addr":6144,"offset":1024,"size":64}}
JSON
jq -ncS '
    def capture($key): {helper:$key, nodes:[[1,2,3,4,5,6,7]], stack_bytes:80,
        peak_bytes:128, released:[3,7], node_bytes:["0a"+("00"*71)]};
    def undo: {call_pc:"0x1280", detach:{load_pc:"0x1270",
        node_bytes:["00"*72,"01"*72,"ff"*72]}};
    [range(29) as $n | {fail_at:(if $n==0 then null else $n end),
        drops:[(capture("node") + (if $n==0 or $n>=27 then undo else {} end)),
               (if $n<21 then capture("box") else empty end)]}]
' >runs
check() {
    "$bin" "$1" image "$2" "$here/../DropImage.lean.inc" \
        "$here/../DropCallers.lean.inc" "$here/../DropDetach.lean.inc"
}
check layout runs >observed
jq -e '.snapshots==2 and (.calls|flatten|length)==50 and
    (.callers.inner|length)==2 and (.callers.outer|length)==6 and .callers.shared==4268' observed >/dev/null
matches() {
    jq -rj ".generated.$1" observed >module
    test "$(shasum -a 256 module | cut -d" " -f1)" = "$2"
}
matches DropImage 7dec954d7a58fcf5c083775ef413aac873e690142b4b42c36a45bebac8ee920f
matches DropCallers bd17527c52f25aa43b177a3934a5839dcec59a6521cb65471ae31d3781b99070
matches DropDetach 3817a5edf74da075bf0dfbc4d18821f973e9bb86676e58cae13c590542df5ff4
reject() {
    if check "$1" "$2" >out 2>err || test -s out; then
        echo "accepted changed $1 or $2" >&2
        exit 1
    fi
    grep -q 'invalid linked history' err
}
for edit in '.end+=4' '.stubs.size=52' '.free+=[2000]' '.entry+=4'; do
    jq "$edit" layout >change
    reject change runs
done
for edit in 'del(.[28])' 'del(.[2].drops[0])' '.[28].fail_at=26' \
    '.[28].drops[0].stack_bytes=30064771073' '.[28].drops[0].helper="wrong"' \
    '.[28].drops[0].nodes[0][2]=true' '.[28].drops[0].node_bytes[0]="ff"' \
    '.[28].drops[0].call_pc="0xdead"' 'del(.[28].drops[0].detach.node_bytes[2])'; do
    jq -cS "$edit" runs >change
    reject layout change
done
echo "history_audit passed"
