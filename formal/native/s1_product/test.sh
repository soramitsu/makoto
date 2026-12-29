#!/usr/bin/env bash
# Generated Lean syntax and VM questions use different literal spellings.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ $# == 0 ]]; then
    bin=$(sh "$here/../../lean/audit/S1/service_build.sh" s1_product "$work/build")
else
    bin=$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$work"
reject() {
    local rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    [[ $rc == 1 && ! -s partial ]]
}

cat >row <<'EOF'
[{"selector":"direct","mixedSource":{"binders":[[3,"Int"],[4,"Bool"]],
  "hyps":[["Prop",true],["Bool",false],["Infix","Le",["Int","-3"],["Var",3]]],
  "claim":["App",["Const","P"],[["Var",4]]]}}]
EOF
"$bin" --questions row >answer
printf '3,4 direct [3:Int 4:Bool] [T f (le i-3 v3)] (P v4)\n' >want
cmp want answer
sed 's/"Const"/"Var"/' row >unknown
reject --questions unknown
reject --steps-items row
reject --steps-calls row "$here/templates/calls.lean.in"

printf '{"package":"steps","files":[],"fns":[],"entry":null,"consts":[],"examples":[],"lemmas":[],"spec_fns":[],"types":[]}' >core
"$bin" --steps-core core >rendered
printf '⟨"steps",[],[],[],[],[],[\n],[],none⟩' >expected
cmp expected rendered
sed 's/"types":\[\]/"types":[{}]/' core >typed
reject --steps-core typed

jq -n '[range(10) | {weights:[[.,1]]}]' >weights
"$bin" --steps-calls weights "$here/templates/calls.lean.in" >calls
"$bin" --steps-moves weights "$here/templates/moves.lean.in" >moves
[[ $(grep -c '^theorem good' calls) -eq 6 && $(grep -c '^theorem good' moves) -eq 4 ]] || exit 1
grep -Fq 'matrix5_0 [5,1]' calls
grep -Fq 'matrix6_0 [6,1]' moves
grep -Fq 'matrix9_0 [9,1]' moves
printf 'sha256:%064d' 0 >base
jq -n '[range(10) | "{}"]' >files
"$bin" --steps-evidence base files "$here/templates/evidence.lean.in" >proof
[[ $(grep -c '^theorem spelled' proof) -eq 10 ]] || exit 1
grep -Fq 'unpack 2 0x7d7b' proof
jq '.[0:9]' files >short
reject --steps-evidence base short "$here/templates/evidence.lean.in"
reject --steps-evidence core files "$here/templates/evidence.lean.in"
echo 'Matched raw questions, typed Core, checker calls and packed file bytes. Rejected malformed inputs.'
