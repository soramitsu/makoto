#!/bin/sh
# Exercise the receipt protocol with small synthetic observations. No Lean proofs are compiled here.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/slot-stack.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    slots=$tmp/target/debug/slot_stack
elif [ "$#" = 1 ]; then
    slots=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
else
    exit 2
fi
cd "$tmp"
reject() {
    status=0
    "$slots" "$@" >partial 2>err || status=$?
    if [ "$status" != 1 ] || [ -s partial ]; then
        echo "accepted or emitted partial evidence for $*" >&2
        exit 1
    fi
    grep -q 'invalid saved-slot stack evidence' err
}
echo '{"fns":[{"name":{"module":"p","name":"a"}},{"name":{"module":"p","name":"b"}}]}' >scalar-core
echo '[[1,1024,0,4],[0,1032,4,12]]' >scalar-table
echo '["p::a","p::b"]' >scalar-names
printf '000000f9e00300f9000040f9000000a9' | xxd -r -p >scalar-code
"$slots" scalar-entries scalar-core scalar-table scalar-names scalar-code >selected
printf '[["p::b",1,1024,0,4],["p::a",0,1032,4,16]]' | cmp - selected
printf '1024' >base
"$slots" scalar-stores base scalar-code >stores
printf '[1024,1036]' | cmp - stores
echo '["p::a","p::a"]' >scalar-invalid
reject scalar-entries scalar-core scalar-table scalar-invalid scalar-code
echo '["p::missing"]' >scalar-invalid
reject scalar-entries scalar-core scalar-table scalar-invalid scalar-code
echo '[[1,1024,0,4],[0,1032,4,16]]' >scalar-invalid
reject scalar-entries scalar-core scalar-invalid scalar-names scalar-code
printf '1' >base
reject scalar-stores base scalar-code
printf '18446744073709551612' >base
reject scalar-stores base scalar-code
printf '1024' >base
head -c 15 scalar-code >partial-word
reject scalar-stores base partial-word
reject scalar-stores base scalar-code extra
invalid() {
    if sh "$here/../link_slot_memory.sh" "$@" >partial 2>err; then
        echo "accepted invalid arguments $*" >&2
        exit 1
    else
        [ "$?" = 2 ] && [ ! -s partial ] && grep -q '^usage:' err || exit 1
    fi
}
invalid
invalid IMAGE OUT EXTRA
invalid --arguments CORE IMAGE OUT
invalid --calls IMAGE OUT CORE DIRECT
invalid --aliases IMAGE OUT DIRECT
invalid --models-only IMAGE OUT
invalid --models-only --calls CORE DIRECT ARGS IMAGE OUT
invalid --unknown IMAGE OUT

ln -s "$(dirname "$here")" release
mkdir out direct arguments out/joint
printf fixture >image
echo '{"functions":[[4,8],[12,4],[16,4]],"base":4}' >layout
echo '[[0,4,0,8],[1,12,8,4]]' >ranges
echo '[[16,"00000000"]]' >symbols
cat >program <<'JSON'
{
  "types":[{"Struct":{"fields":[{"ty":"Bool"},{"ty":{"Int":"U32"}},{"ty":"Bool"}]}}],
  "fns":[
    {"name":{"module":"fixture","name":"wide"},"ret":{"Option":{"Struct":0}},
     "params":[{"mode":"Ghost"},{"mode":"RefMut","local":0},{"mode":"Ref","local":1}],
     "locals":[{"ty":{"Struct":0}},{"ty":{"Slice":{"Int":"U8"}}}]},
    {"name":{"module":"fixture","name":"unknown"},"ret":"Unit",
     "params":[{"mode":"Ref","local":0},{"mode":"RefMut","local":1}],
     "locals":[{"ty":{"Opaque":0}},{"ty":{"Int":"U16"}}]}
  ]
}
JSON
cp program core
"$slots" abi >observed
jq -e '.formatter==16 and .routines==[[4,16,[["Ghost"],["RefMut",12],["Slice",0]]],[12,1,[["Unknown"]]]]' observed >/dev/null
echo '[[4,[[0,12]]],[12,[]],[16,[]]]' >sizes
"$slots" layout >named
jq -e '.names==[[4,"fixture::wide"],[12,"fixture::unknown"]] and .sizes[0]==[4,[[0,12]]]' named >/dev/null
for change in '.fns[1].ret={"Struct":4}' '.fns[0].params[1].local=5' \
    'del(.fns[0].params[1].mode)' '.fns[1].ret={"Int":"Unknown"}'; do
    jq "$change" program >core
    reject abi
done
cp program core
for pc in 4 20; do
    echo "[[$pc,\"00000000\"]]" >symbols
    reject abi
done
echo '[[16,"00000000"]]' >symbols

# Use the checked-in model text and short stand-ins for the proposal
# bytes. A receipt may name only the files matching its current packet.
cp release/link_slot_memory.lean.inc out/LinkSlotMemory.lean
cp release/link_marks/LinkSlotMutationChecks.lean.inc out/LinkSlotMutationChecks.lean
echo '[["batch"],"whole",{"entries":2,"instructions":3,"store_kinds":{"save":1,"indirect":2}}]' >packet
printf batch >out/LinkSlotWords0.lean
printf whole >out/AllLinkedStackWords.lean
"$slots" direct-result >receipt
[ "$(head -n1 receipt)" = "2 3 {'save': 1, 'indirect': 2}" ]
sed '1d' receipt >direct/link-slot-memory.json
"$slots" check-arguments >/dev/null
echo changed >>out/LinkSlotWords0.lean
reject direct-result
echo changed >>image
reject check-arguments
printf fixture >image

cp release/link_slot_memory_arguments.lean.inc out/SlotArguments.lean
cp release/store_effects.lean.inc out/StoreEffects.lean
cp release/slot_argument_store.lean.inc out/SlotArgumentStore.lean
printf env >out/SlotArgumentEnv.lean
printf routine >out/SlotArgumentRoutines0.lean
printf physical >out/ArgumentPhysicalStores.lean
printf control >out/ConditionalCompareOrigins.lean
echo '["env",["routine"],{"indirect_stores":2,"private_stack":1,"incoming_loan":1,
       "routines":[{"writes":[{"pc":8},{"pc":4},{"pc":8}]}]},"physical",{},"control"]' >packet
"$slots" arguments-result >receipt
[ "$(head -n1 receipt)" = '2 1 1 1' ]
sed '1d' receipt >arguments/link-slot-arguments.json
echo changed >>out/ArgumentPhysicalStores.lean
reject arguments-result
"$slots" check-calls >/dev/null
echo >>core
reject check-calls
cp program core

"$slots" aliases >named
jq -e '.already==[4,8]' named >/dev/null
cp release/link_slot_memory_aliases.lean.inc out/SlotStackAliases.lean
printf aliases >out/LinkedStackAliases.lean
echo '[{"additional_store_pcs":[12],"routines":[{}]},"aliases"]' >packet
"$slots" aliases-result >receipt
[ "$(head -n1 receipt)" = '1 1' ]
echo >>named
reject aliases-result

cp release/link_slot_memory_calls.lean.inc out/SlotCallLoans.lean
cp release/slot_call_joint.lean.inc out/joint/SlotCallJoint.lean
printf abi >out/SlotCallTypes.lean
printf call >out/SavedSlotCalls0.lean
printf joint >out/joint/AllCallLoans.lean
echo '["abi",["call"],{"checked_arguments":2,"call_sites":1,"local_stack":1,"unverified_fixed_arguments":[]}]' >packet
echo '[{"calls_with_multiple_loans":1},"joint"]' >joint
"$slots" calls-result >receipt
[ "$(head -n1 receipt)" = '2 1 1 0' ]
sed '1d' receipt >out/link-slot-call-loans.json
"$slots" joint-result >receipt
jq -e '.arguments==2 and .call_sites==1 and .calls_with_multiple_loans==1' receipt >/dev/null
echo >>out/link-slot-call-loans.json
reject joint-result
jq '.[2].unverified_fixed_arguments=[1]' packet >changed
mv changed packet
"$slots" calls-result >receipt
sed '1d' receipt >out/link-slot-call-loans.json
reject joint-result
echo changed >>out/SavedSlotCalls0.lean
reject calls-result
# Pin a one-word indexed writer and three helper calls.
printf 'AAAABBBBCCCCDDDD' >image
echo '[[0,4,0,4],[1,8,4,4],[2,12,8,4],[3,16,12,4]]' >ranges
echo '{"payload::get_prefix":0,"payload::put_span":1,"simdutf8::valid_utf8":2,"payload::put_tagged":3}' >ids
echo '[["payload","put_tagged",[[0],[1]]]]' >cases
"$slots" tag-requests >requests
jq -e '.[0].base==16 and .[0].code==[1145324612] and .[0].target=={get:4,put:8,utf:12}' requests >/dev/null
# A case without arguments has no request. Never write a gap for them.
cp cases saved-cases
echo '[["payload","put_tagged"]]' >cases
reject tag-requests
mv saved-cases cases
echo '[[["event"],[0],true]]' >responses
"$slots" tag-input >input
jq -e '.rows==[[16,[1145324612],[0],["event"]]]' input >/dev/null
echo '[[["event"],[0],false]]' >responses
reject tag-input
echo '[]' >responses
reject tag-input
mv ranges saved
for change in '.[3][2]=15' '.[3][2]=16' '.[3][3]=3' '.[2][0]=1' 'del(.[0])'; do
    jq "$change" saved >ranges
    reject tag-requests
done
echo 'Checked typed arguments, direct and indirect stores, aliases, joint loans and indexed writes'
