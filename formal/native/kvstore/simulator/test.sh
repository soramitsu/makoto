#!/bin/sh
# Exercise the ABI and the modeled imports without Xcode or a live binary.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/simulator"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
printf '\000' >image
# Allocate one word, store and reload its last byte, then free it. On
# allocation failure the branch skips both memory operations and free.
jq -n '
  {entry:4096,constants:[],imports:[[20480,"_calloc"],[20488,"_free"]],
   symbols:[["_mk_fn6",8192],["_mk_drop_mk_s0",8200],["_mk_drop_mk_box_mk_s0",8204]],
   code:([
    ["stp",["x20","x30","[sp, #-0x10]!"]],
    ["mov",["w0","#1"]],
    ["mov",["w1","#8"]],
    ["bl",["0x1034"]],
    ["cbz",["x0","0x1028"]],
    ["mov",["w20","#0xff"]],
    ["strb",["w20","[x0, #7]"]],
    ["ldrb",["w20","[x0, #7]"]],
    ["bl",["0x103c"]],
    ["mov",["w0","w20"]],
    ["ldp",["x20","x30","[sp]","#0x10"]],
    ["ret",[]],
    ["ret",[]],
    ["ldr",["x16","[0x5000]"]],
    ["br",["x16"]],
    ["ldr",["x16","[0x5008]"]],
    ["br",["x16"]]
   ] | to_entries | map([4096+4*.key]+.value))}
' >program
"$bin" image program 0 >normal
"$bin" image program 1 >failed
jq -e '.status==255 and .observed==null and .calls==[[4108,8]] and
       .granted==[[1,21474844672]] and .steps==16 and (.visited|length)==16' normal >/dev/null
jq -e '.status==0 and .observed==1 and .calls==[[4108,8]] and
       .granted==[] and .steps==9 and (.visited|length)==9' failed >/dev/null
refuse() {
    jq "$1" program >changed
    if "$bin" image changed 0 >result 2>diagnostic; then echo "accepted $1" >&2; exit 1; fi
    test ! -s result
    grep -Fq "$2" diagnostic || { cat diagnostic >&2; exit 1; }
}
refuse '.code[0][2][2]="[sp, #-1]!"' 'invalid SP'
refuse '.code[1]=[4100,"ldr",["x0","[sp, #-0x8]"]]' 'unmapped read'
refuse '.code[0]=[4096,"sub",["sp","sp","#16"]]' 'uninitialized stack read'
refuse '.code[2][2][1]="#0"' 'allocation bound'
refuse '.code[5][2][1]="x1"' 'undefined register x1'
refuse '.code[5][2][1]="x18"' 'unmodeled ABI register'
refuse '.code[5]=[4116,"cset",["w20","eq"]]' 'undefined flags'
refuse '.code[6][2][1]="[x0, #8]"' 'unmapped write'
refuse '.code[7][2][1]="[x0, #8]"' 'unmapped read'
refuse '.code[7]=[4124,"mov",["x0","#1"]]' 'invalid free'
refuse '.code[8]=[4128,"mov",["x0","xzr"]]' 'allocated blocks remain at exit'
refuse '.code[9]=[4132,"mov",["x19","xzr"]]' 'return or ABI mismatch'
refuse '.code[13]=[4148,"mov",["x16","#1"]]' 'unknown indirect branch'
refuse '.code[11]=[4140,"b",["0x102c"]]' 'execution outside bound'
echo "Checked allocation success and failure and 14 invalid machine executions"
