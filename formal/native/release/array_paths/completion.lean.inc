theorem nativeFinishes (a : Args) : decoded linked .direct = true ∧ allEffects ∧
    ∃ n, NativeRuns linked .direct a .entry n (expected a) ∧ n ≤ 50*a.count.toNat+41 := by
  obtain ⟨n,run,bound⟩ := allReturns a
  have graph : valid linked .direct = true := by simpa [decoded] using original
  exact ⟨original,nativeEffects,n,nativeOfRuns graph run,bound⟩

theorem reachableMutation : decoded changed .self = true ∧
    advance .self witness .entry = (.begin_ .dense,.next (.body 0)) ∧
    advance .self witness (.body 0) = (.enterSpin,.next .spinning) ∧
    advance .self witness .spinning = (.spin,.next .spinning) ∧
    follows changed (some 59) [59] = true := by decide +kernel

theorem mutationNeverReturns {n v} : ¬NativeRuns changed .self witness .entry n v :=
  fun r => spinsFromEntry (runsOfNative r)

end Norito.Release.ArrayWriteProgress
open Lean Norito.Release.ArrayWriteProgress in
run_cmd do
  for n in [``nativeFinishes,``nativeEffects,``recordLoans,``guardBounds,``reachableMutation,``mutationNeverReturns] do
    for a in ← collectAxioms n do
      unless [``propext,``Quot.sound,``Classical.choice].contains a do throwError "unapproved dependency {a}"
#print axioms Norito.Release.ArrayWriteProgress.nativeFinishes
#print axioms Norito.Release.ArrayWriteProgress.mutationNeverReturns
