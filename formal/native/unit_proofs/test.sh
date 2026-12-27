#!/bin/sh
# An independent pair of literal A64 instructions and minimally typed Core.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/unit-proofs.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
cd "$tmp"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
tool=./target/debug/unit_proofs
refuse() {
    if "$tool" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected output for $1" >&2
        exit 1
    fi
    grep -q 'invalid Unit entry' err
}

printf '\000\000\200\122\300\003\137\326' > code
cat > input <<'JSON'
{"entry":5,"address":1520,"export":1520,"function":{
 "name":{"module":"main","name":"main"},
 "ret":"Unit","params":[],"effects":[],"requires":[],
 "body":[{"kind":{"Return":{"value":null}}}]}}
JSON
"$tool" adapter input code > result
head -1 result | jq -e '.address==1520 and .reachable_words==2 and .core_entry==5' >/dev/null
tail -n +2 result > entry
test "$(shasum -a 256 entry | cut -d' ' -f1)" = caba8d6c2f3a7d982f2ca9186c1cc5ad379f9d6f31166a4c774ee74b9f7a452d
for expr in '.export+=1' '.function.body=[]' '.function.effects=["io"]' \
            '.function.requires=[1]' '.function.ret="Bool"' '.function.params=[0]' \
            '.function.body[0].kind.Return.value=12'; do
    jq "$expr" input > bad
    refuse adapter bad code
done
jq '[[5,1528,0,8,.function],[6,1540,0,8,(.function|.params=[1])]]' input > leaves
"$tool" leaves leaves code > result
head -1 result | jq -e 'length==1 and .[0].name=="main::main" and .[0].id==5' >/dev/null
grep -q '^theorem returns5 : zeroReturn 0x52800000 0xd65f03c0 = true := by decide +kernel$' result
printf '\040\000\200\122\300\003\137\326' > changed
refuse leaves leaves changed
jq '.[0][2]=1' leaves > bad
refuse leaves bad code
cat > proofs <<'JSON'
{"literal::prefix_crc":true,"simdutf8::valid_utf8":true,"frame::inspect_header":true,
 "frame::write_frame":true,"frame::write_header":true,"frame::write_word":true,"frame::crc64_xz":true}
JSON
"$tool" frame proofs > plan
jq -e '. == ["frame-closed","literal-io","literal-cache"]' plan >/dev/null
for dep in $(jq -r 'keys[]' proofs); do
    jq --arg dep "$dep" 'del(.[$dep])' proofs > missing
    refuse frame missing
done
echo 'Unit proofs and frame dependency checks passed'
