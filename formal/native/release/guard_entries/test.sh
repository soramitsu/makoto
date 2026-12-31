#!/bin/sh
# Check the observation and edit protocols without a release image or Lean.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/guard-entries.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    entries=$tmp/target/debug/guard_entries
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
    grep -q 'invalid guarded entry observations' err
}
printf init >kind
echo '{"fns":[{"name":{"module":"sha2","name":"new"}},{"name":{"module":"sha512","name":"new"}}]}' >core
echo '[[0,4,0,4],[1,12,8,4]]' >ranges
echo '{"start":4,"rows":[{"start":4,"size":4},{"start":12,"size":4}]}' >observed
echo '{"rows":[{"name":"sha2::new","fid":0,"site":{"start":4},"depth":16},
               {"name":"sha512::new","fid":1,"site":{"start":12},"depth":32}]}' >input
echo '{"sha2":[1],"sha512":[2]}' >samples
printf '1111----2222' >code
printf '100000000000000020000000' | xxd -r -p >depths
"$entries" jobs >requests
"$entries" init >rows
jq -e 'map([.name,.start,.depths,.samples])==[["sha2",4,[16],[1]],["sha512",12,[32],[2]]]' rows >/dev/null
"$entries" raw >combined
[ "$(cat combined)" = 11112222 ]
echo '["checked",[{},{}]]' >generated
"$entries" gather >complete
printf checked >compiled
cp code image
"$entries" result >accepted
[ "$(head -n1 accepted)" = "2 constructors protected" ]
echo changed >>compiled
reject result
echo '[]' >ranges
reject jobs
printf '00000000' | xxd -r -p >depths
reject init

# Five protected fixtures and one closed unit stub. Changing the stub
# or adding a parameter must prevent generation of the batch.
printf frame >kind
jq -n '{fns:[range(6) | {name:{module:"frame",name:("test"+tostring)},ret:"Unit",
                         test:true,effects:[],requires:[],params:[]}]}
       | .fns[5].name.name="segmented_checksum_has_identical_crc_across_each_join"' >core
jq -n '[range(6) | [.,4+8*.,8*.,8]]' >ranges
jq -n '{rows:[range(5)|{name:("frame::test"+tostring),fid:.,site:{start:(4+8*.)},depth:16}]}' >input
dd if=/dev/zero of=code bs=8 count=5 2>/dev/null
printf '00008052c0035fd6' | xxd -r -p >>code
"$entries" jobs >requests
[ "$(wc -l <requests)" -eq 5 ]
cp code saved
echo altered >code
reject jobs
mv saved code
jq '.fns[0].params=[{}]' core >changed
mv changed core
reject jobs

# Use four real instruction pairs. The frame interpreter takes the
# mutation in its request. The other observers take edited binary code.
jq -c '.[]' "$here/controls.json" >cases
while read -r row; do
    printf '%s' "$row" >case.json
    jq -rj '.kind' case.json >kind
    jq -c '{site:{start:.edit.pc}}' case.json >request
    jq -c '["",{},(if .kind=="frame" or .kind=="sha" then [.edit,""] else .edit end)]' case.json >generated
    jq -rj '.raw' case.json | xxd -r -p >raw
    "$entries" change >result
    if [ "$(cat kind)" = frame ]; then
        jq -es '.[0].mutation==.[1].edit' result case.json >/dev/null
    else
        [ "$(xxd -p result)" = "$(jq -r '.expected' case.json)" ]
    fi
    echo bad >raw
    reject change
    jq '.site.start+=4' request >changed
    mv changed request
    reject change
done <cases
echo 'Checked constructor ranges, closed fixture selection, four altered instructions and 13 refusals'

# A guard slot is 40 bytes under FP. Redirect X8 from FP-8 to FP-40
# and require the changed execution result to use the same edited word.
echo '{"fns":[{"test":true,"ret":"Unit","params":[],"requires":[],"effects":[],
    "name":{"module":"literal","name":"literal_spelling_and_invalid_text"}}]}' >core
echo '{"rows":[{"fid":0,"name":"literal::literal_spelling_and_invalid_text","depth":288,
    "site":{"start":4,"frameDepth":16,"fp_offset":-40,"save":4,"branch":12,"failure":16}}]}' >input
echo '{"start":4,"rows":[{"start":4,"size":16}]}' >observed
echo '[[4,[],[[8,44,"callee",[],[["X8 indirect result",64,24]]]],"complete"]]' >traces
printf 'a82300d1090000944000005400000000' | xxd -r -p >code
"$entries" unit-jobs >requests
[ "$(cat requests)" = '[[0,4]]' ]
"$entries" unit-edit >edit
[ "$(head -n1 edit)" = '[4,8]' ]
[ "$(tail -n+2 edit | xxd -p)" = 'a8a300d1090000944000005400000000' ]
echo '[232,24]' >changed-slot
"$entries" unit-rows >rows
jq -e '.[0][6]==56 and .[0][13]==[0,3506480040,8,44,232,24]' rows >/dev/null
"$entries" unit-body >raw
cmp code raw
echo '[{"entries":[{}]},"checked"]' >generated
printf checked >compiled
"$entries" unit-result >receipt
[ "$(head -n1 receipt)" = 'Checked 1 closed guard fixtures' ]
echo changed >>compiled
reject unit-result
echo changed >>edit
reject unit-rows
echo '[]' >traces
reject unit-edit
jq '.fns[0].effects=["io"]' core >changed
mv changed core
reject unit-jobs

# Both Text guards must belong to the image used by the domain proof.
mkdir -p out/domains
cp code image
hash=$(shasum -a 256 image | cut -d' ' -f1)
printf text >kind
echo '{"start":4,"rows":[{"start":4,"size":8},{"start":12,"size":8}]}' >observed
echo '{"rows":[{"name":"text::empty","site":{"start":4}},
   {"name":"text::owns_validated_bytes_and_preserves_failures","site":{"start":12}}]}' >input
echo '{"imports":[[24,"_memcpy"],[36,"_exit"]]}' >environment
printf '00000000100000000000000020000000' | xxd -r -p >depths
jq -nc --arg hash "$hash" '{image_sha256:$hash,sites:[12],memory_sites:[4]}' >out/domains/domains.json
"$entries" jobs >requests
cut -d' ' -f4- requests | jq -se 'map([.depths,.memcpy,.sites,.memory_sites])==
   [[[0,16],[24],[12],[4]],[[0,32],[24],[12],[4]]]' >/dev/null
echo edited >>image
reject jobs
cp code image
echo '{"imports":[]}' >environment
reject jobs
echo '{"imports":[[24,"_memcpy"]]}' >environment
printf short >depths
reject jobs

# Two compressor callers, one overlap control and the exact compiled
# sources. Do not publish if a model or an observation changed during replay.
printf '{}' >core
canonical=$(shasum -a 256 core | cut -d' ' -f1)
echo '{"rows":[{"name":"sha2::update","site":{"start":4}},
    {"name":"sha512::update","site":{"start":12}}]}' >input
jq -nc --arg h "$hash" --arg c "$canonical" '{image_sha256:$h,sorted_core_json_sha256:$c,
    linked_instructions_checked_for_incoming_calls:4,sites:[
    {pc:4,caller:"sha2::update"},{pc:12,caller:"sha512::update"}]}' >loans
echo '["src",[{"caller":"sha2::update"}],{"routine":"sha2::update"},{"control":1}]' >packet-4
echo '["src",[{"caller":"sha512::update"}],{"routine":"sha512::update"},null]' >packet-12
printf src >out/GuardShaAt4.lean
printf src >out/GuardShaAt12.lean
echo '{}' >before
cp before after
echo '[]' >compressors
echo '[]' >updates
"$entries" update-jobs >requests
"$entries" update-result >receipt
[ "$(head -n1 receipt)" = 'Checked 2 guarded compressor calls and 2 updates' ]
echo changed >>after
reject update-result
cp before after
cp packet-4 saved
jq '.[3]=null' saved >packet-4
reject update-result
jq '.[2]=null' saved >packet-4
reject update-result
jq '.[1][0].caller="sha512::update"' saved >packet-4
reject update-result
mv saved packet-4
echo changed >>out/GuardShaAt4.lean
reject update-result
echo '{"changed":true}' >core
reject update-jobs

# Match the body's check site to the normal-branch proof by name.
mkdir -p release/guard_bodies proofs/normal proofs/bodies
cp "$here/../guard_bodies/groups.json" release/guard_bodies/
"$entries" package-jobs >plan
[ "$(wc -l <plan)" -eq 9 ]
printf proofs-abcd >archive
jq -nc --arg h "$hash" '{image_sha256:$h,body_claims:2,inventory_claims:1,linked_words:4,
    entries:[{name:"example",check:12}]}' >proofs/bodies/package-guards.json
jq -nc --arg h "$hash" '{image_sha256:$h,assumptions:[],
    entries:[{name:"example",check:12,theorems:["ok","ok2"]}]}' >saved
cp saved proofs/normal/normal-guards.json
"$entries" package-result >receipt
tail -n+2 receipt | jq -e '.normal_branch_variants==2 and .guarded_routines==1' >/dev/null
for change in '.image_sha256="other"' '.entries[0].check=16' '.entries[0].name="renamed"' '.entries=[]'; do
    jq "$change" saved >proofs/normal/normal-guards.json
    reject package-result
done
cp saved proofs/normal/normal-guards.json
printf '../proofs-test' >archive
reject package-result
echo '[]' >release/guard_bodies/groups.json
reject package-jobs
echo 'Checked closed Unit, Text, update and package observations with 19 refusals'
