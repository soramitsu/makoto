import Addition
import Observed

namespace Makoto.S1.Production
open Windows

/-- An observed inventory cannot establish a result for an unsupported
program or for a different projection of the same byte string. -/
structure Certified (bytes : CoreBytes.Bytes) (inv : Inventory) : Prop where
  admitted : ∃ p, CoreBytes.Projected bytes decode p
  exactInventory : ∀ p, CoreBytes.Projected bytes decode p → inv = reconstruct p
  replay : Valid inv.goals
  correct : ∀ p, CoreBytes.Projected bytes decode p → Correct (program p)

theorem certify {bytes : CoreBytes.Bytes} {inv : Inventory} {p : Program}
    (parsed : CoreBytes.Projected bytes decode p) (exactList : inv = reconstruct p)
    (checked : Valid inv.goals) : Certified bytes inv := by
  refine ⟨⟨p,parsed⟩,?_,checked,?_⟩
  · intro q other
    cases parsed.unique other
    exact exactList
  · intro q other
    cases parsed.unique other
    exact (exact_goals p).mp ((check exactList).mp checked)

theorem observed_correct : Certified raw inventory := by
  obtain ⟨p,h⟩ := admitted
  exact certify h (observed_obligations p h).1 observed_valid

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
