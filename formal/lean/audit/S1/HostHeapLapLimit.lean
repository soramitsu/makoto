import HostHeapLapEntry
import HostHeapBound
import HostHeapStepBudget

/-! Recover safety under arbitrary interpreter fuel and step budgets.
    Use the original depth throughout and remove only unused stock.
    In a sufficiently long live prefix a smaller fuel runs out before
    execution can leave the proven path. -/
namespace Makoto.S1.HostReserve.StaticBox.Lap
open Schema Raw Full HostLive HostBox
open Across (point put path Cost)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable {obs : Obs} {p : Schema.Program} {f : Func} {o : Oracle}
    {b small : Raw.Budget} {c z : Config Window} {s t : Memory obs}
    {n m : Nat}

/-- One live event charges at most one tick, including callee return. -/
theorem clock (p : Schema.Program) (b : Raw.Budget) (a : Advice) (c : Config Window) :
    (Raw.step machine p b a c).state.ticks ≤ c.ticks+1 := by
  unfold Raw.step
  cases c.live.stack with
  | nil => exact Nat.le_succ _
  | cons h k =>
    cases h with
    | loop l q first =>
      cases q <;> simp only [dispatch,phaseStep] <;>
        (repeat' split) <;> first | exact Nat.le_succ _ | exact Nat.le_refl _
    | block x =>
      rw [dispatch]
      cases machine.fetch x with
      | none => exact Nat.le_succ _
      | some a =>
        rcases a with ⟨stmt,next⟩
        rw [fetch]
        split
        · exact Nat.le_succ _
        dsimp only
        split
        · exact Nat.le_refl _
        exact Nat.le_of_eq (Raw.actionCost _ _ _ _).2

theorem cutoff (ran : path p f b o n c s z t) (long : c.ticks + m ≤ z.ticks) :
    ∃ site ticks, drive machine (HostReserve.engine obs o) p f b m c s =
      .rejected .limit site ticks := by
  induction ran generalizing m with
  | here =>
    have eq : m = 0 := by omega
    subst m
    exact ⟨_,_,rfl⟩
  | @more n c z s t d go rest ih =>
    cases m with
    | zero => exact ⟨_,_,rfl⟩
    | succ m =>
      have step := clock p b d.advice c
      obtain ⟨i,k,cut⟩ := ih (m := m) (by omega)
      obtain ⟨effect,valid,running,none⟩ := go
      refine ⟨i,k,?_⟩
      rw [drive]
      simp only [unspent (.inl running),effect,valid,if_true,running,Bool.false_eq_true,if_false,none,cut]
      rfl

def post : VC.Contract := fun p f _ _ v => Static.Has p false f.ret v

theorem restrict {extra : List Nat} (le : small.steps ≤ b.steps)
    (depth : small.depth = b.depth) (enough : n ≤ s.stock.length) (more : n ≤ m)
    (ok : VC.accept true (post p f) (drive machine (HostReserve.engine obs o)
      p f b m c (VC.Bound.grow s extra))) :
    VC.accept true (post p f) (drive machine (HostReserve.engine obs o) p f small n c s) := by
  rcases StepBudget.compare (cur := machine) (eng := HostReserve.engine obs o)
    (p := p) (f := f) (c := c) (s := s) (n := n) le depth with same | ⟨i,k,cut⟩
  · rw [same]
    rcases VC.Bound.compare (cur := machine) (p := p) (f := f) (o := o)
      (b := b) (c := c) (extra := extra) enough more with eq | ⟨_,i,k,cut⟩
    · rw [eq] at ok
      cases r : drive machine (HostReserve.engine obs o) p f b n c s <;> rw [r] at ok <;> exact ok
    · rw [cut];exact ⟨rfl,rfl⟩
  · rw [cut];exact ⟨rfl,rfl⟩

#print axioms clock
#print axioms cutoff
#print axioms restrict
end Makoto.S1.HostReserve.StaticBox.Lap
