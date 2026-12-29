import HostHeapStepBudget
import HostHeapOnce

/-! For every depth, a check at an adequate step allowance covers
    smaller step budgets, including zero. Stock truncation is handled
    by the existing fuel cutoff, after comparing raw executions. -/
namespace Makoto.S1.HostReserve.VC.Bound
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {p : Schema.Program} {a : Input} {obs : Obs}
  {post : Contract} {limit : Bool} {k n : Nat}

def atSteps (a : Input) (k : Nat) : Input := {a with budget := {a.budget with steps := k}}

theorem restrict (le : k ≤ a.budget.steps)
    (ok : conditions p a obs limit post) :
    conditions p (atSteps a k) obs true post := by
  obtain ⟨depth,f,c,store,idx,start,prep,generated⟩ := safety ok
  refine ⟨depth,f,c,store,idx,start,prep,every.mpr (fun oracle tape => ?_)⟩
  have full := every.mp generated oracle tape
  rw [fixed] at full ⊢
  rcases StepBudget.compare (cur := Raw.machine) (eng := HostReserve.engine obs oracle)
      (p := p) (f := f) (small := (atSteps a k).budget) (b := a.budget)
      (n := a.fuel) (c := c) (s := attach (boot a f store) tape) le rfl with eq | ⟨site,ticks,cut⟩
  · exact eq.symm ▸ full
  · change accept true (post p f) (drive Raw.machine (HostReserve.engine obs oracle) p f
      (atSteps a k).budget a.fuel c (attach (boot a f store) tape))
    rw [cut]
    exact ⟨rfl,rfl⟩

theorem below (le : k ≤ a.budget.steps)
    (ok : conditions p (atFuel a (threshold a.budget)) obs limit (visiblePost post)) :
    verified p (atSteps a k) obs true post := by
  apply exactCheck.mp
  have cut := functionIff.mpr ((exactCheck.mp ok).1 (threshold (atSteps a k).budget))
  exact restrict (a := atFuel a (threshold (atSteps a k).budget)) le cut

/-- It suffices to check safe executions at and above a lower bound on
    steps. This applies with arbitrary loops, host replies and call stacks. -/
theorem cover (steps : Nat)
    (ok : ∀ m, steps ≤ m → conditions p
      (atFuel (atSteps a m) (threshold (atSteps a m).budget)) obs true (visiblePost post)) :
    verified p a obs true post := by
  exact below (a := atSteps a (max steps a.budget.steps)) (k := a.budget.steps)
    (Nat.le_max_right _ _) (ok _ (Nat.le_max_left _ _))

end Makoto.S1.HostReserve.VC.Bound
