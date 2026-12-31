#!/bin/sh
# Check the projection separately from the interpreters and Lean replay.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    tool=$work/target/debug/native_entries
elif [ "$#" = 1 ]; then
    tool=$(realpath "$1")
else
    echo 'usage: sh test.sh [NATIVE_ENTRIES]' >&2
    exit 2
fi
cd "$work"
refuse() {
    rc=0
    "$tool" "$@" >partial 2>reason || rc=$?
    [ "$rc" = 1 ] && [ ! -s partial ] && [ -s reason ] || {
        echo "unexpected verdict for $*" >&2
        exit 1
    }
}
cat >core <<'EOF'
{"entry":0,"fns":[
  {"name":{"module":"main","name":"main"},"ret":"Unit","params":[],"effects":[],"requires":[],
   "body":[{"kind":{"Return":{"value":null}}}]},
  {"name":{"module":"tiny","name":"add"},"ret":"u32","params":[1,2],"effects":[],"requires":[]},
  {"name":{"module":"tiny","name":"rotate"},"ret":"u32","params":[1,2],"effects":[],"requires":[]}
]}
EOF
cat >profile <<'EOF'
{"scalar":["tiny::add"],"kernel":[],"leaves":["main::main"],
 "rotations":{"tiny::rotate":32},"widths":["tiny::add"],"crc-step":["tiny::rotate"]}
EOF
echo '[[2,204,48,8],[0,160,4,8],[1,180,28,16]]' >ranges
printf '%s\n' '[[ "unused" ]]' >terms
printf '_norito_generated_main' >image
end=$(wc -c <image)
dd if=/dev/zero bs=1 count=40 >>image 2>/dev/null
printf '{"symbols":[[0,%d,80,1]],"text":1,"functions":[[80,24,8]]}' "$end" >index
echo 80 >./export
cp "$here/../equivalent.lean.inc" template
test "$("$tool" names)" = '[["tiny::rotate",204,48,8],["main::main",160,4,8],["tiny::add",180,28,16]]'
test "$("$tool" adapter)" = '[24,8]'
test "$("$tool" plan widths)" = '[1]'
test "$("$tool" plan crc-step)" = '[2]'
test "$("$tool" plan scalar)" = '[2,1]'
refuse plan other
refuse scalar
echo '[{"id":1},{"id":2}]' >terms
refuse scalar
echo '[{"id":2},{"id":1},{"id":0}]' >terms
refuse scalar
echo '[{"id":2},{"id":1}]' >terms
"$tool" scalar >packet
jq -e '.entries[0].export==80 and .entries[1].terms.id==2 and
       .entries[2].entry and .entries[2].closed and .entries[2].offset==4 and
       .entries[3].terms.id==1 and .entries[3].closed==false' packet >/dev/null
echo '[[0,0,0,0]]' >index
refuse adapter
echo '[[3,0,0,8]]' >ranges
refuse names
refuse plan widths
echo '{"start":100,"terminal":200,"slot":300}' >observed
echo '{"expected":["tiny::add"],"rows":[{"name":"tiny::add","site":{"checkAt":100,"failure":124,"fp_offset":-8}}]}' >./reload
printf '\001\000\000\000' >code
dd if=/dev/zero bs=1 count=20 >>code 2>/dev/null
printf '\002\000\000\000' >>code
cp "$here/../guard_proposition.lean.inc" template
"$tool" guards >packet
jq -e '.entries[0].call==2 and .entries[0].words==[1,0,0,0,0,0]' packet >/dev/null
grep -q '"spill":18446744073709551608' packet
head -c 27 code >short
mv short code
refuse guard-controls
echo '{"y":2,"a":[1,2]}' >data
test "$("$tool" canonical data)" = '{"a":[1,2],"y":2}'
test "$("$tool" emit data)" = '{"y": 2, "a": [1, 2]}'
echo 'Checked retained entry selection, projection order, adapter ranges and guard words.'
