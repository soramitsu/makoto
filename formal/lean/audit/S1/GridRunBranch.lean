import GridRunGuard
import GridRunStep

/-! Both pairs of owning slots must be clear before revisiting the
branch. Ordinary scratch slots may retain scalar values. -/
namespace Makoto.S1.Grid
open Forest (Roots State Delta Action Attempts effect)

def Vacant (s : Frame) (r : Nat) (gap : Nat := 13) :=
  ∀ d, d = r+gap ∨ d = r+gap+14 → s d = none ∧ s (d+1) = none

structure Ready (ns : List Nat) (s : Frame) (a : Roots) (x : Int) (gap : Nat := 13) : Prop where
  base : State ns s a
  arg : s (ns.length+1) = some (.num .u8 x)
  free : Vacant s ns.length gap

def Complete (ns : List Nat) (oracle : Heap.Oracle) (x : Int) (lo bound : Nat)
    (run : Nat → Action) (xs : Attempts) (s : Frame) (cursor : Nat) (a : Roots) (gap : Nat := 13) :=
  ∃ t, (∀ fuel, bound < fuel → run fuel s cursor = some (t,cursor+xs.length)) ∧
    Ready ns t (effect oracle x xs cursor a) x gap ∧ Delta ns.length lo (ns.length+gap+28) s t

variable {ns : List Nat} {q : Shape} {s t : Frame} {a b : Roots} {x : Int}
  {lo hi n k cursor : Nat} {oracle : Heap.Oracle}

theorem Ready.transfer {gap : Nat} (before : Ready ns s a x gap) (arr : State ns t b)
    (d : Delta ns.length lo hi s t) (low : ns.length+1 < lo)
    (off : ∀ j, j = ns.length+gap ∨ j = ns.length+gap+14 → j+1 < lo ∨ hi ≤ j) :
    Ready ns t b x gap := by
  refine ⟨arr,(d.off _ (by omega) (by omega)).trans before.arg,?_⟩
  intro j pos
  have := off j pos
  exact ⟨(d.off _ (by omega) (by omega)).trans (before.free j pos).1,
    (d.off _ (by omega) (by omega)).trans (before.free j pos).2⟩

theorem Shape.branch_ok (bounded : q.Bounded) (fit : q.Fits n k)
    (ready : Ready q.sizes s a x) (idx : Counters s q.sizes.length n k)
    (small : Ty.u8.Fits x) :
    let r := q.sizes.length
    Complete q.sizes oracle x (r+9) 0
      (fun _ => q.branch (q.yes.step oracle r (r+13) 15) (q.no.step oracle r (r+27) 27))
      (q.visit n k cursor a) s cursor a := by
  let r := q.sizes.length
  obtain ⟨t,tested,stored,d⟩ := q.test_ok bounded fit ready.base idx
  have current := ready.transfer stored d (by omega) (by intros; omega)
  have pos := idx.keep d (Nat.le_refl _) (by omega)
  obtain ⟨tiny,_,_,_,_,_,_,_,yes,no,_⟩ := bounded
  cases choice : q.takeYes n k a
  · obtain ⟨out,done,arr,stable⟩ :=
      Call.step_ok 27 oracle cursor stored pos current.arg small (Nat.le_refl _) (by omega) tiny no fit.2.2
        (current.free (r+27) (.inr rfl))
    refine ⟨out,?_,?_,(d.widen (by omega) (by omega)).trans (stable.widen (by omega) (by omega))⟩
    · intro fuel enough
      simp [branch,tested,choice,visit,r,done]
    · simp only [visit,pick,choice,Bool.false_eq_true,if_false,effect]
      exact current.transfer arr stable (by omega) (by intros; omega)
  · obtain ⟨out,done,arr,stable⟩ :=
      Call.step_ok 15 oracle cursor stored pos current.arg small (Nat.le_refl _) (by omega) tiny yes
        (fit.2.1 (takeYes_positive choice))
        (current.free (r+13) (.inl rfl))
    refine ⟨out,?_,?_,(d.widen (by omega) (by omega)).trans (stable.widen (by omega) (by omega))⟩
    · intro fuel enough
      simp [branch,tested,choice,visit,r,done]
    · simp only [visit,pick,choice,if_true,effect]
      exact current.transfer arr stable (by omega) (by intros; omega)

end Makoto.S1.Grid
