import Scheduled
import Table
import Observed

namespace Makoto.S1.Production
open Windows

/-- An observed inventory cannot establish a result for an unsupported
program or for a different projection of the same byte string. -/
structure Certified (bytes : CoreBytes.Bytes) (inv : Inventory) : Prop where
  admitted : ∃ p, CoreBytes.Projected bytes decode p
  exactInventory : ∀ p, CoreBytes.Projected bytes decode p → inv = reconstruct p
  replay : Valid inv.goals
  evaluation : Evaluates inv.goals
  packageCorrect : ∀ p, CoreBytes.Projected bytes decode p → Package.Correct (table p)

theorem Certified.correct {bytes : CoreBytes.Bytes} {inv : Inventory}
    (cert : Certified bytes inv) (p : Program) (parsed : CoreBytes.Projected bytes decode p) :
    Correct (program p) :=
  (cert.packageCorrect p parsed).execution

theorem certify {bytes : CoreBytes.Bytes} {inv : Inventory} {p : Program}
    (parsed : CoreBytes.Projected bytes decode p) (exactList : inv = reconstruct p)
    (checked : Valid inv.goals) : Certified bytes inv := by
  refine ⟨⟨p,parsed⟩,?_,checked,(evaluated_iff _).mpr checked,?_⟩
  · intro q other
    cases parsed.unique other
    exact exactList
  · intro q other
    cases parsed.unique other
    apply Package.sound
    apply (package_iff p).mp
    rw [exactList] at checked
    exact (evaluated_iff _).mpr checked

theorem observed_correct : Certified raw inventory := by
  obtain ⟨p,h⟩ := admitted
  exact certify h (observed_obligations p h).1 observed_valid

theorem observed_scheduled (p : Program) (parsed : CoreBytes.Projected raw decode p)
    (x y : Int) (pre : Pre p x y) (v : Value) :
    Stacks.Exits (program p) (Stacks.localDriver Frame Value)
      (Stacks.start (program p) 5 (entry x y)) v ↔ v = .num .u32 (x+y) := by
  apply scheduled_iff p _ x y pre
  exact (valid_iff p).mpr (observed p parsed)

theorem observed_run (p : Program) (parsed : CoreBytes.Projected raw decode p)
    (x y : Int) (pre : Pre p x y) :
    Terminates (program p) (addition p).body (entry x y) ∧
    ∀ t flow checks, Run (program p) (addition p).body (entry x y) t flow checks →
      checks ∧ (flow = .cut ∨
        flow = .ret (.num .u32 (x+y)) ∧ t = store (entry x y) (x+y) ∧ wf (x+y)) := by
  have ok := observed_correct.correct p parsed
  have input : ((program p).lookup 5).pre (entry x y) := ⟨x,y,rfl,pre⟩
  refine ⟨(ok.total 5 _ input rfl).1, ?_⟩
  intro t flow checks ran
  obtain ⟨h,out⟩ := ok.safe 5 _ input t flow checks ran
  refine ⟨h,?_⟩
  rcases out with stop | ⟨v,rfl,post⟩
  · exact .inl stop
  · change (addition p).post _ _ _ at post
    obtain ⟨z,rfl,eq,fit,hz⟩ := post
    change z = x+y at hz
    cases hz
    exact .inr ⟨rfl,eq,fit⟩

end Makoto.S1.Production
