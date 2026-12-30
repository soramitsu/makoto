#!/bin/sh
# Compare generated text and omissions. The standalone fixture is for the
# renderer only. Lean checks the real projected paths in the --slots run.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/slot-claims.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -gt 0 ]; then
    exe=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
else
    mkdir "$tmp/term_bindings" "$tmp/slot_claims"
    cp -R "$here/../term_bindings/src" "$here/../term_bindings/Kamotsu.toml" "$tmp/term_bindings/"
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/slot_claims/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/slot_claims" build >&2
    exe=$tmp/slot_claims/target/debug/slot_claims
fi
cd "$tmp"

# Reject invalid combinations before creating output or launching the observer.
invalid_request() {
    if MAKOTO_SLOT_CLAIMS="$exe" sh "$here/../scalar_progress.sh" missing missing out "$@" >result 2>error; then
        echo 'accepted invalid scalar request' >&2
        exit 1
    else
        test "$?" = 2
    fi
    test ! -s result
    test ! -e out
}
invalid_request --only payload::write_bool
invalid_request --physical direct
invalid_request --slots --replay reference
invalid_request --slots --only payload::read_word
invalid_request --slots --only payload::write_bool --only unknown

# One private trace has a byte store, a copy and a return. The final
# store is present in the linked routine but no sampled path visits it.
echo '0100003913000094c0035fd602000039' | xxd -r -p > words
jq -cn '
{
    base:16, entries:[40,64], foreign:[96], indirect:[16,28],
    groups:[range(0;4) as $b | {
        bits:$b, namespace:("FormatCases"+($b|tostring)), args:"out cap", binders:"(out cap : BitVec 64)",
        lines:[["v0","BitVec 64","out + 1"],["v1","BitVec 64","v0 + 2"],
               ["v2","Bool","decide (cap > 1)"],["v3","BitVec 64","out + 3"]],
        routes:[range(0;9) as $j | [$j,"[(16,true)]",3]],
        rows:[range(0;9) as $j | {
            decisions:[[16,"v2",true]], visits:[16,20,24],
            stores:[16], events:[[16,"output","v1","1"],[20,"output","out","cap"]],
            calls:(if $j == 0 then [[20,64]] else [] end)
        }]
    }]
}' > observation

project() {
    "$exe" "$1" "$2" "$here/Route.lean.inc" "$here/Window.lean.inc" "$here/snippets.json"
}
project observation words >packet
jq -e '(.[1]|length)==4 and .[2].source_paths==36 and .[2].reached_indirect_stores==[16] and
       .[2].source_unreachable_stores==[28] and .[2].memcpy_pcs==[20]' packet >/dev/null
jq -j '.[0]' packet > LiteralMachine.lean
jq -j '.[1][0]' packet > LiteralWindows0.lean
jq -j '.[1][3]' packet > LiteralWindows3.lean
shasum -a 256 -c <<'SUMS'
74270114358192a77d9014a1f2b77c250d88dab7c09c0efc91d35a6f98ce65ce  LiteralMachine.lean
add411fb781b379f66b6c514ce3a1d0a9b269f58aaea490699dc10b2ebd1d493  LiteralWindows0.lean
b57865c7f1311486d27441420581cb8c5a9001eb544fb3efd4d587d17011ee14  LiteralWindows3.lean
SUMS
# v3 is outside the dependency chain. A change to v0 must reach the result.
jq -c '.groups[0].lines[3][2]="out + 99"' observation > changed
project changed words | cmp packet -
jq -c '.groups[0].lines[0][2]="out + 99"' observation > changed
project changed words > other
if cmp -s packet other; then exit 1; fi
reject() {
    if project "$1" "$2" > partial 2> diagnostic || [ -s partial ] ||
       ! grep -q 'invalid formatter observations' diagnostic; then
        echo 'expected rejection without partial output' >&2
        exit 1
    fi
}
for change in 'del(.groups[3])' 'del(.groups[0].routes[3])' '.groups[0].rows[0].events=[]' \
              '.groups[2].rows[4].decisions[0][2]=false' '.groups[0].routes[5][2]=1' \
              '.groups[1].lines[0][2]="v1 + 2"' '.groups[0].rows[0].visits[1]=28' \
              '.groups[0].rows[0].stores += [24]' '.groups[0].namespace="FormatCases2"'; do
    jq -c "$change" observation > changed
    reject changed words
done
head -c 3 words > short
reject observation short
echo 'Checked formatter cases, dependency slicing, store coverage and trace controls.'

# Scalar sites 16 and 20 are data stores. Site 24 was visited but has a
# different ABI role. Site 28 was never reached on a returning path.
echo '09692138010000390200003903000039c0035fd6' | xxd -r -p > tinycode
jq -cn '{
  fid:1, start:16, indirect:[16,20,24,28], visits:[16,20,24,32], returns:2, excluded:["test"],
  binders:"(a0len a1 a2 observe : BitVec 64) (flag0 flag1 flag2 flag3 : BitVec 1) (initialBytes : BitVec 64 → BitVec 8)",
  vars:["a0len","a1","a2","observe","flag0","flag1","flag2","flag3"], memory:true, extra:[],
  lines:[["v0","BitVec 64","a1 + 1"],["v1","Bool","decide (a2 < a0len)"],
         ["v2","Bool","v1 || !v1"],["v3","BitVec 64","v0 + 3"]],
  roots:["v1","v2"],
  events:[[20,"v2","a1",1,"a0len"],[16,"v2","v0",1,"a0len"],[16,"v1","a1",1,"a0len"]]
}' > tiny
jq -c '.events = [[16,"v2","a1",1,"a0len"]] | {pc:16,original:.,changed:(.events[0][2]="a2")}' tiny > tinycontrol

scalar() {
    "$exe" --scalar "$1" "$2" "$here/Access.lean.inc" "$here/Bounds.lean.inc" \
        "$here/Spill.lean.inc" "$here/Physical.lean.inc"
}
control() {
    "$exe" --control "$1" "$2" "$here/Access.lean.inc"
}
scalar tiny tinycode > packet
jq -e '.[3]=={start:16,store_pcs:[16,20],excluded_stores:[28],other_abi_stores:[24],
              path_events:3,finite_returns:2,excluded_paths:["test"]}' packet >/dev/null
jq -j '.[0]' packet > Bounds.lean
jq -j '.[1]' packet > Spill.lean
jq -j '.[2]' packet > Physical.lean
control tinycontrol tinycode > Control.lean
shasum -a 256 -c <<'SUMS'
a0eb5bbd5816637d544da3cc736ed77523a6729d950fc377a4f6b4125e019031  Bounds.lean
96613a131e3b1c44377d0f59753c8528625876c4f5f6b5c40b9411516743f4a0  Spill.lean
0e8f8b366319a3b3a14ae0f55dcbbf60f38cc2b35ed45c4990756f4991566694  Physical.lean
b847c31953eff14601f31db532961a1b54cc123e03fd00d2f16708c97d3beea5  Control.lean
SUMS
jq -c '.events |= reverse | .lines[3][2]="v0 + 7"' tiny > changed
scalar changed tinycode | cmp packet -
reject_scalar() {
    if "$@" > partial 2> diagnostic || [ -s partial ] ||
       ! grep -q 'invalid scalar store observations' diagnostic; then
        echo 'expected scalar rejection without partial output' >&2
        exit 1
    fi
}
for change in '.events=[]' '.returns=0' '.events[1][4]="a1"' '.events[0][0]=32' \
              '.events[0][0]=17' '.lines[0][2]="v1"' '.roots[0]="v15"'; do
    jq -c "$change" tiny > changed
    reject_scalar scalar changed tinycode
done
reject_scalar scalar tiny short
for change in '.changed.memory=false' '.original.extra=["x"]' '.pc=20' \
              '.changed.vars[1]="a2"' '.changed.events=[]' '.original.returns=0'; do
    jq -c "$change" tinycontrol > changed
    reject_scalar control changed tinycode
done
echo 'Checked scalar declarations, physical widths, store coverage and Boolean controls.'

# The source observer interns expressions before dropping unused terms.
# v2 and v3 are reused. v4 is dead. Equal lengths are grouped in traversal
# order before balancing the three unequal buckets.
"$exe" --catalog > catalog
jq -e '(.leaves | unique | length)==20 and (.writers | unique | length)==20 and
       (.leaves - .writers | length)==6 and (.writers | index("payload::write_bool")) != null' catalog >/dev/null
cat > returns <<'RETURNS'
{"pc":16,"callees":[],"domain":"v0","bound":null,"returns":[[7,"v1"],[2,"v0"],[3,"false"],[7,"v0"],[7,"v0"]],
 "excluded":["loop"],"binders":"(x : BitVec 8) (initialBytes : BitVec 64 → BitVec 8)",
 "vars":["x"],"memory":true,"extra":[],"witness":null,
 "lines":[["v0","Bool","decide (x < 4)"],["v1","Bool","decide (x == 2)"],["v2","Bool","v1 || v0"],
          ["v3","Bool","!v0"],["v4","BitVec 8","x + 1"]]}
RETURNS
printf '01000014c0035fd6' | xxd -r -p > leaf
"$exe" --finish returns leaf > result
jq -e '.[1] == {
    pc:16,instruction_bound_including_ret:7,finite_return_paths_lifted:5,path_lengths:[2,3,7],
    unreturned_paths_excluded_by_coverage:["loop"],internal_callees:[],
    machine_sha256:"8260e6ee3a78da22e3766a5067bcaf17328db809c21f18dbea646802bd7fb997",
    proof_sha256:"03b290e1808cac03f6bde5b8819bf95c406adfd6bcb14a8d89cdf4f6afa8645f"
}' result >/dev/null
jq -j '.[0]' result > ScalarProgress.lean
echo '03b290e1808cac03f6bde5b8819bf95c406adfd6bcb14a8d89cdf4f6afa8645f  ScalarProgress.lean' | shasum -a 256 -c -
jq -c '.witness=[{x:2},true] | .callees=null' returns > witness
"$exe" --finish witness leaf > yes
jq -e '(.[1]|has("proof_sha256")|not) and
       (.[0]|contains("theorem concreteWitness :   covered 2 (fun _ => 0)"))' yes >/dev/null
jq -c '.bound=1 | .witness[1]=false' witness > small
"$exe" --finish small leaf > no
jq -e '.[1].instruction_bound_including_ret==1 and
       (.[0]|contains("theorem concreteWitness : ¬ covered 2 (fun _ => 0)"))' no >/dev/null

reject_claim() {
    if "$exe" "$@" > partial 2> diagnostic || [ -s partial ] || ! grep -q 'invalid scalar' diagnostic; then
        echo "expected refusal for $*" >&2
        exit 1
    fi
}
for change in '.returns=[]' '.returns[0][0]=0' '.memory=false' '.extra=["second"]' \
              '.lines[0][2]="v3"' '.lines[1][0]="v4"' '.lines[1][2]=.lines[0][2]' \
              '.vars=["y"]' '.witness[0].y=2' '.witness[1]=0' '.bound=-1' '.domain="v81"'; do
    jq -c "$change" witness > changed
    reject_claim --finish changed leaf
done
# BL, BLR, branch beyond end, branch before start and truncated word.
for bytes in 00000094 00003fd6 01000014 ffffff17 0000; do
    printf '%s' "$bytes" | xxd -r -p > bad
    reject_claim --finish returns bad
done
reject_claim --finish returns leaf leaf
printf 'c0035fd609692138' | xxd -r -p > store
"$exe" --mutate store | jq -e '.==[4,"0x38216909","0x38226909"]' >/dev/null
"$exe" --change store > changed
printf 'c0035fd609692238' | xxd -r -p > expected
cmp changed expected
test "$("$exe" --digest store)" = "$(shasum -a 256 store | cut -d' ' -f1)"
reject_claim --change changed
cat store store > twice
reject_claim --change twice
reject_claim --mutate twice
reject_claim --mutate leaf

# Physical replay requires the exact regenerated store events and both
# earlier Lean artifacts. The report links the unchanged prior receipt.
jq -cn --arg bounds "$(shasum -a 256 returns | cut -d' ' -f1)" \
       --arg spill "$(shasum -a 256 witness | cut -d' ' -f1)" \
       '{observed:{start:16,store_pcs:[20]},
         saved:{start:16,store_pcs:[20],source_sha256:$bounds,saved_bytes_sha256:$spill}}' > saved
"$exe" --rebind saved returns witness | jq -e '.==true' >/dev/null
reject_claim --rebind saved changed witness
reject_claim --rebind saved returns changed
jq -c '.observed.store_pcs=[]' saved > changed
reject_claim --rebind changed returns witness

jq -c '{kind:"slots",entries:{"payload::write_bool":.saved},control:{pc:20}}' saved > proof
"$exe" --report proof leaf returns > slots
jq -c '{kind:"physical",model:"M",common:"C",entries:{"payload::write_bool":"P"}}' proof > physical
"$exe" --report physical leaf slots > applied
jq -e --arg source "$(shasum -a 256 slots | cut -d' ' -f1)" \
    '.source_receipt_sha256==$source and .proofs["payload::write_bool"]=="P"' applied >/dev/null
reject_claim --report physical store slots
for change in '.entries={"frame::write_word":"P"}' '.entries={"other":"P"}' '.entries={}' \
              '.kind="progress"' 'del(.model)' '.kind="unknown"'; do
    jq -c "$change" physical > changed
    reject_claim --report changed leaf slots
done
echo 'Checked scalar return budgets, two concrete witnesses and receipt binding. Rejected 30 changes.'

# Private formatter. The four altered load/store sites must be found in
# the actual instruction stream. The host executes each emitted change.
: > empty
printf '%s' '68004039800600398802003980044039' | xxd -r -p > cached
echo '{"mode":"plan"}' > plan
"$exe" --cache plan cached | jq -e '
    (.samples|length)==9 and .states==[[0,0],[1,0],[0,1],[1,1]] and
    .controls==[[0,960496744,{},[0,0]],[4,956301952,{},[0,0]],
    [8,956301992,{},[0,0]],[12,960495744,{"body_utf":0},[1,1]]]' >/dev/null
reject_cache() {
    if "$exe" --cache "$@" > partial 2> diagnostic || [ -s partial ] ||
       ! grep -q 'invalid formatter' diagnostic; then
        echo 'expected private formatter rejection' >&2
        exit 1
    fi
}
for n in 0 4 8 12; do
    cp cached bad
    printf '\000' | dd of=bad bs=1 seek="$n" conv=notrunc 2>/dev/null
    reject_cache plan bad
done
echo '{"mode":"updates","cap":11,"tag":2,"body":3,"tag_utf":1,"ready":[0,0],"writes":[[0,1],[0,0],[1,1],[1,0]]}' > updates
check_cache() {
    jq -c "$1" updates > request
    "$exe" --cache request empty | jq -e ".==$2" >/dev/null
}
check_cache '.' '[0,1]'
check_cache '.ready=[0,1]|.writes|=.[0:2]' '[0]'
check_cache '.ready=[1,0]|.writes|=.[2:4]' '[1]'
check_cache '.ready=[1,1]|.writes=[]' '[]'
check_cache '.tag_utf=0|.writes|=.[0:2]' '[0]'
check_cache '.cap=10|.writes=[]' '[]'
for change in '.writes|=reverse' '.writes|=.[0:2]' '.writes[0][1]=0' '.writes+=.writes' \
              '.cap=5' '.cap=6' '.cap=10' '.tag_utf=0' '.tag_utf=2' '.ready=[2,0]' '.ready=[1,0]'; do
    jq -c "$change" updates > request
    reject_cache request empty
done
echo '{"mode":"cancel","base":{"domain":["v0"],"guards":["v9","v8","v9","v10"],"goals":["v2"]},
      "helper":{"domain":["v0"],"guards":["v4","v8"],"goals":["v3","v2","v3"]}}' > cancel
"$exe" --cache cancel empty | jq -e '.==[["v10","v9"],["v4"],["v3"]]' >/dev/null
jq '.helper.domain=[]' cancel > request
reject_cache request empty

jq -cn '{mode:"theorem",paths:[range(0;9)|"v"+tostring],cases:36,binders:"(x : Bool)",
         claim:"v1",lines:[["v0","Bool","!x"],["v1","Bool","v0 || x"],["v2","Bool","false"]]}' > theorem
"$exe" --cache theorem empty > body
cat > expected <<'PROOF'
theorem cacheEquivalent (x : Bool) :
  let v0 : Bool := !x
  let v1 : Bool := v0 || x
  v1 = true := by
  bv_decide (config := {binaryProofs := false, trimProofs := false})
PROOF
cmp expected body
for change in '.cases=35' '.paths[0]="v1"' '.claim="v10"'; do
    jq -c "$change" theorem > request
    reject_cache request empty
done
echo '{"mode":"report","symbol":"formatter","seen":100,"mutations":4}' > report
"$exe" --cache report empty | jq -e '.cache_states==4 and .public_shape_classes==9 and .mutation_checks==4' >/dev/null
jq '.mutations=3' report > request
reject_cache request empty
echo 'Checked cache visits, store order, shared guards and theorem text. Rejected 20 changes.'

# An ordinary archive, even with an accurate inventory of names, cannot
# replace the independently replayed scalar report.
mkdir suspect
"$exe" --catalog | jq '{entries:(.leaves | map({key:.,value:{}}) | from_entries)}' > suspect/scalar-progress.json
reject_transfer() {
    if "$exe" "$@" > partial 2> diagnostic || [ -s partial ] ||
       ! grep -q 'unrecognized scalar proof archive' diagnostic; then
        echo "accepted a substituted scalar reference with $1" >&2
        exit 1
    fi
}
reject_transfer --pinned suspect
reject_transfer --match suspect .
rm suspect/scalar-progress.json
reject_transfer --pinned suspect
echo 'Rejected missing and substituted scalar archives.'
