import HostTaskGrowth

/-! Preserve the entire mixed path, including the prefix executed
    before the first handoff. A different scheduler cannot repair a
    previously reached non-limit fault by changing only cutoffs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


variable {m k : Driver obs} {a : HostBox.Request obs} {o : Heap.Oracle}
    {x y : Phase obs} {why : Raw.Full.Fault}

theorem Extends.through (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle)
    (h : Extends m k) : Extends (machine p b o m) (machine p b o k) := by
  refine ⟨h.arithmetic,?_⟩
  intro q prior
  simp only [machine,driver,fallback] at prior ⊢
  cases created : make p b q with
  | some d => rfl
  | none =>
    cases wrapped : wrapper p b q with
    | some w => rfl
    | none => exact h.keep q (by simpa only [created,wrapped] using prior)

theorem Extends.mixed (h : Extends m k) (go : Step p f a m x y)
    (ok : y ≠ .jobs (.fault .limit)) : Step p f a k x y := by
  cases go with
  | spent => exact .spent
  | core => exact .core
  | jobs step => exact .jobs ((h.through _ _ _).step step (fun e => ok (by rw [e])))

theorem Extends.runs (h : Extends m k) (ran : Reach p f a m x y)
    (ok : y ≠ .jobs (.fault .limit)) : Reach p f a k x y := by
  induction ran with
  | refl => exact .refl
  | more prior go ih =>
    apply Reach.more _ (h.mixed go ok)
    apply ih
    intro e
    cases e
    cases go with
    | jobs step => cases step

theorem Extends.persistent (h : Extends m k)
    (bad : Coverage.FailedRun bs p a m why) (real : why ≠ .limit) :
    Coverage.FailedRun bs p a k why := by
  obtain ⟨q,start,ran⟩ := bad
  exact ⟨q,start,(h.through _ _ _).path ran (by simp [real])⟩

variable [Meaning]

theorem Extends.stillOpen (h : Extends m k) (bad : Coverage.FailedRun bs p a m why)
    (real : why ≠ .limit) : ¬ Service.Correct p a f k (Dispatch.read bs a) :=
  (h.persistent bad real).notSafe


#print axioms Extends.through
#print axioms Extends.mixed
#print axioms Extends.runs
#print axioms Extends.persistent
#print axioms Extends.stillOpen
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
