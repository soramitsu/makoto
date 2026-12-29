#!/bin/sh
# A two-function ARM64 graph. Only the checker reads these instructions.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/test-rank.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
[ "$#" -le 1 ] || exit 2
if [ "$#" -eq 1 ]; then cp "$1" "$tmp/archive"; fi
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
cd "$tmp"
check() {
    ./target/debug/call_rank emit "$1" "$2" "$here/../call_graph.lean.inc" "$here/../call_graph_branches.lean.inc"
}
reject() {
    if check "$@" > partial 2> err || [ -s partial ]; then
        echo 'unexpected acceptance or partial rank proof' >&2
        exit 1
    fi
    grep -q 'incomplete linked call graph' err
}
cat > layout <<'JSON'
{"base":4096,"file":0,"stop":4112,"functions":[[4096,12],[4108,4]],"imports":[],"links":[],"depths":[]}
JSON
# NOP, BL to the other function, RET, RET.
printf '\037\040\003\325\002\000\000\224\300\003\137\326\300\003\137\326' > text
check text layout > report
jq -e '.routines==2 and .transfers==1 and .max_rank==2 and .instructions==4 and
       (.checks[0] | contains("4096 4108 4096 3 0xd65f03c094000002d503201f")) and
       (.definitions | contains("if pc == 4096 then 2"))' report >/dev/null
cp text changed
printf '\377\377\377\227' | dd of=changed bs=1 seek=4 conv=notrunc 2>/dev/null
reject changed layout
for edit in '.functions[0][1]=8' '.functions[1][0]+=4' '.stop+=4' '.functions[0][0]=0'; do
    jq -c "$edit" layout > altered
    reject text altered
done
echo 'Checked packed instruction chunks, call rank and five rejections'

# Validate the independent Flow projection against a tiny ADRP/LDR/BR
# stub. Keep both the slot and the original instruction bytes bound.
rank=./target/debug/call_rank
cp text image
printf '\020\000\000\220\020\012\100\371\000\002\037\326' >>image
cat >view <<'JSON'
{"segment":[4096,0,28],"text":[4096,0,16],"functions":[[4096,0,12],[4108,12,4]],
 "imports":[[4112,"_memcpy"]],"probes":[],"bindings":[[4112,"_memcpy",1,0]],"depths":[]}
JSON
refuse() {
    if "$rank" "$@" >partial 2>err || [ -s partial ] || ! grep -q 'incomplete linked call graph' err; then
        echo "unexpected check result for $*" >&2
        exit 1
    fi
}
"$rank" layout image view >observed
jq -e '.imports==["_memcpy"] and .links[0][5]==4112 and .functions==[[4096,12],[4108,4]]' observed >/dev/null
for edit in '.bindings[0][0]+=8' '.bindings[0][1]="_memmove"' '.bindings[0][2]=2' \
            '.bindings[0][3]=1' '.functions[1][1]=0' '.probes=[4]' '.segment[2]=24'; do
    jq -c "$edit" view >altered
    refuse layout image altered
done
printf 'text\000view\000' >paths
"$rank" sources paths >before
jq -e --arg hash "$(shasum -a 256 text | cut -d' ' -f1)" '.text==$hash' before >/dev/null
image_hash=$(shasum -a 256 image | cut -d' ' -f1)
jq -n --arg id "$image_hash" '{image_sha256:$id,objects:2}' >summary
jq -n --arg id "$image_hash" '{image_sha256:$id,objects:[{base:$id},{base:$id}]|map(tojson)}' >bundle
echo '{"result":{"tail":1}}' >branches
echo '{"result":["invalidSlot"]}' >edits
echo '{"mode":"replay","root":"/repo","image":"/lib","out":"/out"}' >request
"$rank" report image summary bundle branches edits before before request >receipt
jq -e --arg h "$(shasum -a 256 before | cut -d' ' -f1)" '
    .verification_sources_sha256==$h and .reproduce.replay[-1]==$h and
    .rejected_word_mutations==["invalidSlot"] and .unconditional_branches.tail==1' receipt >/dev/null
jq '.objects[1]="{\"base\":\"other\"}"' bundle >different
refuse report image summary different branches edits before before request
refuse report image summary bundle branches edits before different request
refuse report text summary bundle branches edits before before request
echo 'Checked Flow slot and file ranges, bundle identity and immutable source observations'
[ "$#" -eq 1 ] || exit 0
# The historical image also has two Darwin probes and 246 transfers.
sh "$here/../call_graph.sh" --emit archive > graph
jq -e '.routines==156 and .transfers==246 and .max_rank==5 and .instructions==11417 and
       .probes==2 and (.checks|length)==100' graph >/dev/null
jq -r .definitions graph > defs
jq -r '.checks[]' graph > claims
test "$(shasum -a 256 < defs | cut -d ' ' -f 1)" = ee0beda786a1f00abc5ceaecc0e2dcc19250b2a3587f7a423a838e862266f3b4
test "$(shasum -a 256 < claims | cut -d ' ' -f 1)" = ca1a80dbe34fbcc6d280e533c485a5a17086c9450f135a9171bb2596a34001d1
echo 'The archived image reproduced all 100 call-graph claims'
