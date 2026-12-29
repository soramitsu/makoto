import WriterFixtureRank
@0@@1@
namespace Norito.Release.WriterFixtures
open Norito.Release.Acyclic Norito.Release.Guards Norito.Release.GuardReload
def normalPick (fallback : List Nat → Nat → Bool) (reloaded : Nat → Bool) (h : List Nat) (p : Nat) :=
  if cookieChecks.contains p then reloaded p else fallback h p
theorem joined (args : List Nat → Nat → UtfArgs) (pick : List Nat → Nat → Bool) (reloaded : Nat → Bool)
    (normal : ∀ p ∈ cookieChecks, reloaded p = true) {pc cap} (incl : (pc,cap) ∈ entries) :
    ∃ n, Returns realProgram (normalPick pick reloaded) (callee args) [] pc n ∧ n ≤ cap := by
  obtain ⟨n,run,lim⟩ := reducedReturn args (normalPick pick reloaded) incl
  refine ⟨n,transport ?_ run,lim⟩
  intro h p op atPC
  cases info : originals p with
  | none => exact .inl (by simpa [realProgram,info] using atPC)
  | some w =>
    obtain ⟨q,lift,actual,known⟩ := exactBranches p (by simp [info])
    rw [lift] at atPC
    cases atPC
    exact .inr ⟨p+4,q,rfl,actual,by simpa [normalPick,known] using normal p known⟩
def reloadResult (slide : W) (pc dst : Nat) (code : List Nat) (t : State) :=
  ((decodeAll pc code).map (fun ops => (execute slide ops pc t).1 == dst)).getD false
@2@@3@end Norito.Release.WriterFixtures
open Lean in
run_cmd do
  for n in [@4@] do
    for a in ← collectAxioms n do
      unless [``propext,``Quot.sound,``Classical.choice].contains a do throwError "unexpected dependency {a}"
@5@
