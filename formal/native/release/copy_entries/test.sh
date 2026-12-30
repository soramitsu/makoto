#!/bin/sh
# Exercise the receipt protocol with small synthetic observations. No Lean proofs are compiled here.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/copy-entries.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    entries=$tmp/target/debug/copy_entries
elif [ "$#" = 1 ]; then
    entries=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
else
    exit 2
fi
cd "$tmp"
reject() {
    if "$entries" "$@" >partial 2>err || [ -s partial ]; then
        echo "accepted or emitted partial evidence for $*" >&2
        exit 1
    fi
    grep -q 'invalid linked copy evidence' err
}
invalid() {
    if sh "$here/../copy_progress.sh" "$@" >partial 2>err; then
        echo "accepted invalid arguments $*" >&2
        exit 1
    else
        [ "$?" = 2 ] && [ ! -s partial ] && grep -q '^usage:' err || exit 1
    fi
}
invalid
invalid --core CORE --out DIR
invalid --image IMG --out DIR --core CORE --vector VECTOR
invalid --image IMG --out DIR --core CORE --slots --assign UTF8 CONTROL
invalid --image IMG --out DIR --core CORE --assign UTF8
invalid --image IMG --out DIR --core CORE --unknown
mkdir -p out/payload out/text out/assign utf8 control vector scalar
hash() { shasum -a 256 <"$1" | cut -d ' ' -f1; }
cat >core <<'END'
{"fns":[{"name":{"module":"payload","name":"copy_bytes"}},
        {"name":{"module":"text","name":"copy"}},
        {"name":{"module":"text","name":"assign"}},
        {"name":{"module":"simdutf8","name":"valid_utf8"}}]}
END
echo '[[0,4,0,4],[1,8,4,4],[2,12,8,4],[3,16,12,4]]' >ranges
printf '01000000020000000300000004000000' | xxd -r -p >image
image_sha=$(hash image)
echo '{"imports":[[44,"_memcpy"],[48,"___stack_chk_fail"],[52,"_memmove"],[56,"_exit"]]}' >links
echo '{"observed":{"shift":16,"used":65536},"count":1,"seen":[0]}' >observed
"$entries" assignment >request
jq -e '.base==12 and .code==[3] and .validator==16 and (.imports|length)==4 and .copy==null' request >/dev/null
"$entries" assign >body
printf '03000000' | xxd -r -p | cmp - body
id=0
for name in payload text; do
    printf '{"image_sha256":"%s","id":%d,"symbol_instructions":1,"domain":"slice"}' "$image_sha" "$id" >"$name.header"
    echo '[[],["zero"],[0],null,[]]' >"$name.zero"
    echo '[["predicate"],["a","b"],[0],1,[]]' >"$name.positive"
    "$entries" "$name" >body
    "$entries" "$name-metadata" >request
    jq -e --arg name "$name" '.payload==($name=="payload")' request >/dev/null
    id=1
done
"$entries" progress >data
jq -e '.payload.rows[0][1]==1 and .text.rows[1][1]==2 and .text.memcpy==44 and .assign==null' data >/dev/null
"$entries" slots >data
jq -e --arg digest "$(hash core)" '.core_sha256==$digest and .assign.pc==12 and .assign.seen==[0]' data >/dev/null
for report in vector/utf8-progress.json scalar/utf8-scalar-progress.json control/bounds.json; do
    printf '{"image_sha256":"%s"}' "$image_sha" >"$report"
done
echo source >utf8/Utf8Complete.lean
printf '{"image_sha256":"%s","source_sha256":"%s","start":16,"main_instruction_bound":"88*(end-start)+404"}' \
    "$image_sha" "$(hash utf8/Utf8Complete.lean)" >utf8/utf8-complete.json
"$entries" bound >data
jq -e '.imports==[44,52] and .memcpy==44 and .pc==12 and .validator==16 and .bound=="88*(end-start)+404"' data >/dev/null

# A synthetic proof source suffices here. The sibling copy_paths fixture
# checks the generated theorems and replays the independent candidate.
printf assign >kind
echo proof >out/TextAssign.lean
printf '["proof\\n",{"image_sha256":"%s","proof_sha256":"%s","entries":{"text::assign":{"caller_path_lengths":[1,2]}}}]' \
    "$image_sha" "$(hash out/TextAssign.lean)" >packet
"$entries" receipt >answer
sed '1,2d' answer | jq -e '.entries["text::assign"].caller_path_lengths==[1,2]' >/dev/null
echo changed >>out/TextAssign.lean
reject receipt
echo changed >>utf8/Utf8Complete.lean
reject bound
echo source >utf8/Utf8Complete.lean
echo '{}' >control/bounds.json
reject bound
cp links good
echo '{"imports":[[44,"_memcpy"],[48,"_memcpy"]]}' >links
reject slots
echo '{"imports":[[44,"_exit"]]}' >links
reject progress
mv good links
echo '[]' >payload.positive
reject progress
echo '[[],[],[],null,[]]' >payload.positive
jq '.id=1' payload.header >bad
mv bad payload.header
reject payload
jq '.symbol_instructions=2' text.header >bad
mv bad text.header
reject text
jq '.[2][2]=13' ranges >bad
mv bad ranges
reject assign
echo 'Checked linked copy observations, assignment dependencies, return edges and changed receipts'
