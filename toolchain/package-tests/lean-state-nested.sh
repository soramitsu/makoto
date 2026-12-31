# Two loops with a call that Lean knows nothing of, the replay of the proof,
# and what the replay refuses: another mode, no Lean, a changed report. Then
# a function that writes the state after the call, and another function with
# the same body.
. "$here/lib-state.sh"
with_lean
# Neither a module in the current directory nor its toolchain file may run.
export LEAN_PATH=.
loops source 'touch(&mut state, j);'
learn source --compare all lean-full-state ../proof
proved
flat proof/learn.json | grep '^\.equivalence\.' > report
states report << 'END'
equivalence.method "core-lean-full-state-v1"
equivalence.mode "lean-full-state"
equivalence.mutable_parameters[0] 2
equivalence.lean.protocol "lean4-leanchecker-v1"
equivalence.lean.theorem "MakotoProof.equivalent"
equivalence.lean.version "4.30.0"
END
must test "$(grep -c '^\.equivalence\.mutable_parameters\[' report)" = 1
must grep -Eq '^\.equivalence\.lean\.source_digest "sha256:[0-9a-f]{64}"$' report
sed 's/\(kernel_digest\) .*/\1 KERNEL/' report | record 'the equivalence'
printf invalid > proof/MakotoEquivalent.olean
printf invalid > proof/lean-toolchain
replay proof
proved
replay proof --equivalence lean-full-state
proved
ELAN_HOME=$absent
replay proof
refuses
ELAN_HOME=$elan
replay proof --equivalence full-state
refuses
cp proof/learn.json original
for member in protocol source_digest; do
    note "another $member in the report"
    cp original proof/learn.json
    graft proof/learn.json "set .equivalence.lean.$member \"wrong\""
    replay proof
    refuses
done
for inner in 'touch(&mut state, j); state = 0;' 'identical(&mut state, j);'; do
    note "$inner"
    loops source "$inner"
    learn source --compare all lean-full-state ../bad
    refuses
    must test ! -e bad
done
