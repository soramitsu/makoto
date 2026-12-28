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
