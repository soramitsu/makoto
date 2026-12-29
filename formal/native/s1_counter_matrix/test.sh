#!/usr/bin/env bash
# Small independent examples cover exact integer normalization, truth
# propagation, length proofs, stopped prefixes and malformed syntax.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ $# = 0 ]]; then
    bin=$(sh "$here/../../lean/audit/S1/service_build.sh" s1_counter_matrix "$work")
else
    bin=$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$work"
goal() {
    jq -nc --arg text "$1" --arg route "${2:-direct}" --arg kind "${3:-bounds}" \
        '{statement:$text,selector:$route,class:$kind}' >input
}
refuse() {
    local rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    [[ $rc = 1 && ! -s partial ]]
}
expect() {
    "$bin" derive input >actual
    printf '%s' "$1" >expected
    cmp expected actual
}

goal $'∀ (x : Int),\n  (3 : Int) ≤ (x + x)'
expect '[1,[[["1","-1"]]],[[["atom",["-2","1"]]],[],0,[]],false]'
goal $'∀ (x : Int) (y : Int),\n  x = y'
expect '[2,[[["-1","-1","1"]],[["0","1","-1"],["-1","1","-1"]]],[[["atom",["0","1","-1"]],["atom",["0","-1","1"]],["and",0,1]],[],2,[]],false]'
goal $'∀ (x : Int),\n  (h1 : x > (0 : Int)) →\n  x > (0 : Int)'
expect '[1,[[["-1","0"]]],[[["atom",["0","-1"]],["not",0]],[1],1,[]],false]'
goal $'∀ (x : Int) (y : Int) (z : Int),\n  (h1 : x < y) →\n  (h2 : y < z) →\n  (h3 : z < x) →\n  x = (0 : Int)'
"$bin" derive input | jq -e '.[2][3]==[1] and .[1]==[[["-1","-1","1","0"],["-1","0","-1","1"],["-1","1","0","-1"]]]' >/dev/null
header='∀ (p : MakotoPkg.m_main.T_Pair) (q : MakotoPkg.m_main.T_Pair),'
length='  (h1 : (Makoto.Seq.len q.f_left.f_bytes) = (3 : Int)) →'
premises="$header"$'\n'"$length"$'\n  (h2 : p = q) →\n'
claim='  (2 : Int) < (Makoto.Seq.len p.f_left.f_bytes)'
goal "$premises$claim" congruence
expect '[0,[[["-1"]]],[2,3,true],false]'
jq '{goals:[. + {prepared:false,id:"id",carriers:[],hyps:[],claim:[]}]}' input >inventory
"$bin" project inventory | jq -e '.rows==[["id","bounds","congruence",0,[[["-1"]]]]] and
    .data.controls=={constantEdits:1,omittedBinder:1,removedLengthFacts:1,unknownSelector:1,unsupportedClaim:1}' >/dev/null
jq '.goals[0].prepared=true' inventory >edited
refuse project edited
goal "$premises$claim" bounds
refuse derive input
goal "$premises$claim" congruence postcondition
refuse derive input
goal "$premises${claim/2/3}" congruence
refuse derive input
goal "$header"$'\n'"$length"$'\n'"$claim" congruence
refuse derive input

goal $'∀ (s : List Int),\n  (h1 : (Makoto.Seq.len s) = (18446744073709551617 : Int)) →\n  (18446744073709551616 : Int) < (Makoto.Seq.len s)' bounds
expect '[0,[[["-1"]]],[18446744073709551616,18446744073709551617,true],false]'
goal $'∀ (s : List Int),\n  (h1 : (Makoto.Seq.len s) = (8 : Int)) →\n  (Makoto.Seq.len (Makoto.V2.list_slice s (2 : Int) (5 : Int))) > (0 : Int)'
"$bin" derive input | jq -e '.[3] == true' >/dev/null
for claim in 'x = false' 'x ≤ x ≤ x' 'x = missing' 'x = x.f_bytes' 'x = x junk' \
    '∀ w0 : Int, (∀ w0 : Int, w0 = w0)' '∀ w0 : Int, w0 = x'; do
    goal $'∀ (x : Int),\n  '"$claim"
    refuse derive input
done
goal $'∀ (x : Int),\n  (h2 : x = x) →\n  x = x'
refuse derive input
goal $'∀ (x : Int) (x : Int),\n  x = x'
refuse derive input
goal $'∀ (x : Int),\n  x = x' unrecognized
refuse derive input
goal $'∀ (x : Int),\n  x = x' direct unknown
refuse derive input
echo 'Checked typed statements, bounds, integer normalization, branch order, cycles and edits.'
