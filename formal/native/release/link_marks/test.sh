#!/bin/sh
# A caller reserves 128 bytes, saves X30, calls the second function,
# restores X30, releases the frame and returns.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/link-marks.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
cd "$tmp"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
tool=./target/debug/link_marks
template=$here/LinkedReturn.lean.inc
echo 'ff0302d1fd7b07a904000094fd7b47a9ff030291c0035fd6c0035fd6' | xxd -r -p > image
echo '00000000800000008000000080000000800000000000000000000000' | xxd -r -p > depths
echo '{"functions":[[0,24],[24,4]],"base":0,"file":0,"imports":[],"probes":[],"fatal":[]}' > layout
"$tool" image layout depths "$template" > report
jq -e '.[3].instructions==7 and .[3].counts=={saved:1,restored:1,returns:2,direct_calls:1} and
       [.[3].routines[].saved]==[true,false] and (.[1]|length)==1' report > /dev/null
jq -j '.[0]' report > LinkImage.lean
jq -j '.[1][0]' report > LinkRoutines0.lean
jq -j '.[2]' report > LinkedReturn.lean
shasum -a 256 -c <<'SUMS'
ef82db5990eda60e4440ff53a10e1e399a61223675cb5b67949efdc823698cc4  LinkImage.lean
41afebda7bf052572f5909e9208574742c578d51a9c7e9f568aad49ab6a9605b  LinkRoutines0.lean
14ce4e548b1fcd7d30364427de5abdc3568027309cfb925c544fb4890fad5881  LinkedReturn.lean
SUMS
reject() {
    if "$tool" "$@" >partial 2>error || [ -s partial ] || ! grep -q 'invalid linked return observations' error; then
        echo 'expected a failed return-address projection without partial output' >&2
        exit 1
    fi
}
# Remove save, replace reload by a second save, remove the call,
# change the call destination and introduce an unreachable instruction.
for edit in 's/fd7b07a9/00008052/' 's/fd7b47a9/fd7b07a9/' 's/04000094/00008052/' \
            's/04000094/05000094/' 's/ff0302d1/02000014/'; do
    xxd -p image | sed "$edit" | xxd -r -p > changed
    reject changed layout depths "$template"
done
for edit in '.functions[1][0]=28' '.file=4' '.probes=[4]' '.functions=[]'; do
    jq -c "$edit" layout > changed
    reject image changed depths "$template"
done
: >empty
reject image layout empty "$template"
reject image layout depths empty
reject image layout depths "$template" extra

"$tool" image layout depths --stack > stack
jq -e '.[2].entries==2 and .[2].instructions==7 and
       .[2].store_kinds=={idle:6,save:1} and [.[2].routines[].owns_saved_lr]==[true,false]' stack > /dev/null
jq -j '.[0][0]' stack > LinkSlotWords0.lean
jq -j '.[1]' stack > AllLinkedStackWords.lean
shasum -a 256 -c <<'SUMS'
8544788d9e9e0fb1e5d8c5acf39412556ac2b6a29b5a16810d282230e360e1e9  LinkSlotWords0.lean
534ec0c703400da4c1138c2cd08c3906a823c5780d1849d6a13f285a8c7d8148  AllLinkedStackWords.lean
SUMS
xxd -p image | sed 's/ff0302d1/02000014/' | xxd -r -p > changed
reject changed layout depths --stack
reject image layout empty --stack

# CSEL picks one of two addresses in a 128-byte frame. Both choices
# must fit and a site already claimed by the preceding pass is excluded.
echo 'ff0302d1e9430091ea8300912b018a9a610100f9ff030291c0035fd6' | xxd -r -p > code
echo '00000000800000008000000080000000800000008000000000000000' | xxd -r -p > frame
jq -c '.functions=[[0,28]] | .already=[]' layout > aliases
alias_model=$here/Aliases.lean.inc
"$tool" code aliases frame "$alias_model" --aliases > extra
jq -e '.[0].additional_store_pcs==[16] and .[0].routines[0].stores[0].origins==[-112,-96]' extra > /dev/null
jq -j '.[1]' extra > LinkedStackAliases.lean
echo '248b1df4c2b56537834bbbc334e63fd78cb670f16195ca0f9183188f4d32e3ba  LinkedStackAliases.lean' | shasum -a 256 -c
jq -c '.already=[16]' aliases > reused
"$tool" code reused frame "$alias_model" --aliases > extra
jq -e '.[0].additional_store_pcs==[] and .[0].routines==[]' extra > /dev/null
xxd -p code | sed 's/ea830091/ea030291/' | xxd -r -p > outside
"$tool" outside aliases frame "$alias_model" --aliases > extra
jq -e '.[0].additional_store_pcs==[]' extra > /dev/null
reject code aliases empty "$alias_model" --aliases
reject code aliases frame empty --aliases

# At PC 16 the callee requires two separate extents. Removing either
# register from the joint footprint must invalidate completeness in Lean.
echo 'ff0302d1fd7b07a9e0430091e1c3009104000094fd7b47a9ff030291c0035fd6c0035fd6' | xxd -r -p > caller
echo '000000008000000080000000800000008000000080000000800000000000000000000000' | xxd -r -p > levels
jq -c '.functions=[[0,32],[32,4]] | .names=[[0,"call::example"]] |
       .sizes=[[0,[]],[32,[[0,16],[1,16]]]]' layout > abi
routine=$here/CallRoutine.lean.inc
joint=$here/CallJoint.lean.inc
"$tool" caller abi levels "$routine" --calls > packet
jq -e '.[2].checked_arguments==2 and .[2].local_stack==2 and .[2].call_sites==1 and
       .[2].unverified_fixed_arguments==[] and [.[2].routines[0].loans[].offset]==[-112,-80]' packet >/dev/null
jq -j '.[0]' packet > SlotCallTypes.lean
jq -j '.[1][0]' packet > SavedSlotCalls0.lean
jq -c '.[2] + {proof_modules:{SavedSlotCalls0:"fixture"}}' packet > receipt
"$tool" --joint receipt "$joint" > bundle
jq -e '.[0].calls_with_multiple_loans==1 and [.[0].rejected_argument_omissions[].omitted_register]==[0,1]' bundle >/dev/null
jq -j '.[1]' bundle > AllCallLoans.lean
shasum -a 256 -c <<'SUMS'
c05c08e622f8be3993da84769001390509e5626c49bb3d8be406f1b1d77cd500  SlotCallTypes.lean
45d350052b2636740f346b3c8870c8529e9fceeb3c85c33250a90bceefc67de4  SavedSlotCalls0.lean
cc75ddf610e81718147c651c71a7314662f180d01a4b19dd7484004bed78ede1  AllCallLoans.lean
SUMS
# Passing through a parent extent is distinct from computing a local pointer.
xxd -p caller | sed 's/e0430091/02008052/' | xxd -r -p > inherited
jq -c '.sizes[0][1]=[[0,16]]' abi > parent
"$tool" inherited parent levels "$routine" --calls > packet
jq -e '.[2].checked_arguments==2 and .[2].local_stack==1 and
       [.[2].routines[0].loans[].root]==[0,31]' packet >/dev/null
# The first byte of the saved word is excluded. The gap stays visible
# in the receipt, so the host cannot claim a complete theorem.
jq -c '.sizes[1][1][0][1]=105' abi > changed
"$tool" caller changed levels "$routine" --calls > packet
jq -e '.[2].unverified_fixed_arguments==[{pc:16,callee:32,reg:0,extent:105}]' packet >/dev/null
for edit in '.sizes[1][1][0][1]=0' '.sizes[1][1][0][0]=31' '.sizes[1][1][0][0]=1' 'del(.names)'; do
    jq -c "$edit" abi > changed
    reject caller changed levels "$routine" --calls
done
for edit in '.routines[0].loans[0].offset="bad"' '.proof_modules={"wrong":""}' 'del(.routines)'; do
    jq -c "$edit" receipt > changed
    reject --joint changed "$joint"
done
reject caller abi empty "$routine" --calls
reject --joint receipt empty

# The indirect result lives in x8. Ghosts have no runtime slot, a slice
# carries its descriptor, two scalar words consume two registers, and
# an unknown layout blocks any further register placement.
cat > parameters <<'JSON'
{"formatter":64,"routines":[
 [0,16,[["RefMut",8]]],
 [32,17,[["Ghost"],["Slice",0],["Value",16],["Ref",20],["Value",24],["Unknown"],["RefMut",8]]],
 [48,8,[["Value",16],["Value",16],["Value",16],["Value",16],["RefMut",8]]]]}
JSON
"$tool" --abi parameters > registers
jq -e '.==[[0,[[0,8]]],[32,[[8,17],[4,24]]],[48,[]],[64,[[3,2],[4,2]]]]' registers >/dev/null
jq -c '.formatter=0' parameters > changed
reject --abi changed
echo '210500f940043fa9006820f8' | xxd -r -p > operands
"$tool" --decode operands > decoded
jq -e '.==[[9,8,8],[2,-16,16],null]' decoded >/dev/null
reject --decode empty

# X9 names private stack bytes and X0 names exactly eight incoming bytes.
echo 'ff0302d1e9430091402944fa210100f9010000f902008052ff030291c0035fd6c0035fd6' | xxd -r -p > store_code
jq -c --slurpfile regs registers '.sizes=[$regs[0][0]]' abi > origins
claim=$here/StoreRoutine.lean.inc
physical=$here/PhysicalStore.lean.inc
flags=$here/FlagOrigins.lean.inc
"$tool" store_code origins levels "$claim" --stores "$physical" "$flags" > stores
jq -e '.[2].indirect_stores==2 and .[2].private_stack==1 and .[2].incoming_loan==1 and
       [.[2].routines[0].writes[].root]==[31,0] and .[4].mutated_pc==8' stores >/dev/null
jq -j '.[0]' stores > SlotArgumentEnv.lean
jq -j '.[1][0]' stores > SlotArgumentRoutines0.lean
jq -j '.[3]' stores > ArgumentPhysicalStores.lean
jq -j '.[5]' stores > ConditionalCompareOrigins.lean
shasum -a 256 -c <<'SUMS'
cdd5c8458d45ea37eb9aef03f01f1337e23ff68e8b5344c95ae6688eb1bd0746  SlotArgumentEnv.lean
0e1e78153b14eb2aa2046535149912fa831aa000f11b4e89db49824df1bc23c1  SlotArgumentRoutines0.lean
7e5bd93fcd5831000341bde403c5ce2edb1455b23e0fda6dd8e4be48aba30efc  ArgumentPhysicalStores.lean
80f3af15f42d552aa4639d324207f161bb459cf74aaa249a0f512cebd397880f  ConditionalCompareOrigins.lean
SUMS
jq -c '.sizes[0][1][0][1]=7' origins > short
"$tool" store_code short levels "$claim" --stores "$physical" "$flags" > stores
jq -e '.[2].indirect_stores==1 and .[2].incoming_loan==0' stores >/dev/null
xxd -p store_code | sed 's/402944fa/401100b1/' | xxd -r -p > changed
reject changed origins levels "$claim" --stores "$physical" "$flags"
reject store_code origins levels "$claim" --stores "$physical" empty
reject store_code origins levels "$claim" --stores "$physical"

if [ "${LINK_MARKS_CHECK_LEAN:-0}" = 1 ]; then
    cp "$here/../../Flow.lean" Flow.lean
    cp "$here/../link_register.lean.inc" LinkRegister.lean
    { echo 'import Flow'; cat "$here/../guards.lean.inc"; } > GuardModel.lean
    cp "$here/../link_slot_memory.lean.inc" LinkSlotMemory.lean
    cp "$here/LinkSlotMutationChecks.lean.inc" LinkSlotMutationChecks.lean
    cp "$here/../link_slot_memory_arguments.lean.inc" SlotArguments.lean
    cp "$here/../link_slot_memory_aliases.lean.inc" SlotStackAliases.lean
    cp "$here/../link_slot_memory_calls.lean.inc" SlotCallLoans.lean
    cp "$here/../slot_call_joint.lean.inc" SlotCallJoint.lean
    cp "$here/../store_effects.lean.inc" StoreEffects.lean
    cp "$here/../slot_argument_store.lean.inc" SlotArgumentStore.lean
    export LEAN_PATH=$tmp
    for name in Flow LinkRegister LinkImage LinkRoutines0 LinkedReturn GuardModel LinkSlotMemory \
                LinkSlotWords0 AllLinkedStackWords LinkSlotMutationChecks SlotArguments SlotArgumentEnv \
                StoreEffects SlotArgumentStore SlotArgumentRoutines0 ArgumentPhysicalStores ConditionalCompareOrigins \
                SlotStackAliases LinkedStackAliases SlotCallLoans SlotCallTypes SavedSlotCalls0 \
                SlotCallJoint AllCallLoans; do
        lean -j1 -DwarningAsError=true -R . -o "$name.olean" "$name.lean"
        leanchecker "$name"
    done
fi
echo 'Verified return-address, stack-store, indirect-store, finite-alias and call-extent projections and their controls.'
