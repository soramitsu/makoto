import HostHeapSmaller

/-! Fixed depth and a guaranteed return at one step bound suffice for
    safety below it and a mandatory return above it. No termination
    premise is needed about larger executions or different fuel stocks. -/
namespace Makoto.S1.HostReserve.VC.Bound
open Schema Raw.Full HostLive HostBox
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {p : Schema.Program} {a : Input} {obs : Obs} {post : Contract} {k : Nat}

theorem increase (le : a.budget.steps ≤ k) (ok : conditions p a obs false post) :
    conditions p (atSteps a k) obs false post := by
  obtain ⟨depth,f,c,store,idx,start,prep,gen⟩ := ok
  refine ⟨depth,f,c,store,idx,start,prep,every.mpr (fun oracle tape => ?_)⟩
  have paid := every.mp gen oracle tape
  rw [fixed] at paid ⊢
  change accept false (post p f) (drive Raw.machine (HostReserve.engine obs oracle) p f
    (atSteps a k).budget a.fuel c (attach (boot a f store) tape))
  rcases StepBudget.compare (cur := Raw.machine) (eng := HostReserve.engine obs oracle)
      (p := p) (f := f) (small := a.budget) (b := (atSteps a k).budget)
      (n := a.fuel) (c := c) (s := attach (boot a f store) tape) le rfl with eq | ⟨site,ticks,cut⟩
  · rw [← eq]
    exact paid
  · change accept false (post p f) (drive Raw.machine (HostReserve.engine obs oracle) p f
      a.budget a.fuel c (attach (boot a f store) tape)) at paid
    rw [cut] at paid
    exact nomatch paid.2

theorem above (le : a.budget.steps ≤ k)
    (ok : conditions p (atFuel a (threshold a.budget)) obs false (visiblePost post)) :
    verified p (atSteps a k) obs false post := by
  apply exactCheck.mp
  have more : threshold a.budget ≤ threshold (atSteps a k).budget := by
    simp only [threshold,atSteps]
    omega
  have paid := functionIff.mpr ((exactCheck.mp ok).2 rfl _ more)
  exact increase (a := atFuel a (threshold (atSteps a k).budget)) le paid

/-- In particular this holds with nested calls and arbitrary host and
    allocator answers. Only the bound on steps varies, never the depth. -/
theorem sufficient
    (ok : conditions p (atFuel a (threshold a.budget)) obs false (visiblePost post)) :
    (∀ m, verified p (atSteps a m) obs true post) ∧
      ∀ m, a.budget.steps ≤ m → verified p (atSteps a m) obs false post := by
  refine ⟨fun m => ?_,fun _ h => above h ok⟩
  rcases Nat.le_total m a.budget.steps with h | h
  · exact below h ok
  · exact exactCheck.mp (safety (exactCheck.mpr (above h ok)))

end Makoto.S1.HostReserve.VC.Bound
