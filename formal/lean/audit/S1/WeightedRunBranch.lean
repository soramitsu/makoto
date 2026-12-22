import WeightedRunGuard
import GridRunCountdown

/-! No slice precondition is needed for the untaken arm. Both pairs
of owning slots are available on entry and vacant on return. -/
namespace Makoto.S1.Weighted
open Forest (Roots Action effect)
open Grid (Counters Ready Complete)

def Shape.gap (q : Shape) := 4 + 7*q.layers.length + q.guard.slots

def Shape.action (q : Shape) (oracle : Heap.Oracle) : Action :=
  let r := q.sizes.length
  let d := q.layers.length
  q.branch (step q.yes oracle r d (r+4+7*d+q.guard.slots) (2+9*d+q.guard.sites))
    (step q.no oracle r d (r+18+7*d+q.guard.slots) (14+9*d+q.guard.sites))

variable {q : Shape} {s : Frame} {a : Roots} {x : Int} {oracle : Heap.Oracle}
  {last sum cursor : Nat}

theorem Shape.branch_ok (bounded : q.Bounded) (fit : q.Fits last sum)
    (ready : Ready q.sizes s a x q.gap)
    (idx : Counters s (q.sizes.length+7*q.layers.length-3) last sum) (small : Ty.u8.Fits x) :
    Complete q.sizes oracle x (q.sizes.length+7*q.layers.length+4) 0
      (fun _ => q.action oracle) [(0,(q.pick last sum a).atPoint last sum)] s cursor a q.gap := by
  let r := q.sizes.length
  let d := q.layers.length
  obtain ⟨safe,selected⟩ := fit a ready.base.len ready.base.typed
  obtain ⟨t,tested,stored,change⟩ := q.test_ok bounded safe ready.base idx
  unfold gap at ready ⊢
  obtain ⟨tiny,_,_,nonempty,_,_,yes,no,_⟩ := bounded
  have pos := List.length_pos_iff.mpr nonempty
  have current := ready.transfer stored change (by omega) (by intros; omega)
  have pair := idx.keep change (by omega) (by omega)
  cases choice : q.takeYes last sum a
  · simp only [pick,choice,Bool.false_eq_true,if_false] at selected ⊢
    obtain ⟨out,done,arr,stable⟩ :=
      Grid.Call.step_ok (14+9*d+q.guard.sites) oracle cursor stored pair current.arg small
        (by omega) (by omega) tiny no selected
        (current.free (r+18+7*d+q.guard.slots) (by omega))
    change step q.no oracle r d (r+18+7*d+q.guard.slots) (14+9*d+q.guard.sites) t cursor =
      some (out,cursor+1) at done
    refine ⟨out,?_,?_,(change.widen (by omega) (by omega)).trans
      (stable.widen (by omega) (by omega))⟩
    · intro fuel enough
      simp [action,branch,tested,choice,r,d,done]
    exact current.transfer arr stable (by omega) (by intros; omega)
  · simp only [pick,choice,if_true] at selected ⊢
    obtain ⟨out,done,arr,stable⟩ :=
      Grid.Call.step_ok (2+9*d+q.guard.sites) oracle cursor stored pair current.arg small
        (by omega) (by omega) tiny yes selected
        (current.free (r+4+7*d+q.guard.slots) (by omega))
    change step q.yes oracle r d (r+4+7*d+q.guard.slots) (2+9*d+q.guard.sites) t cursor =
      some (out,cursor+1) at done
    refine ⟨out,?_,?_,(change.widen (by omega) (by omega)).trans
      (stable.widen (by omega) (by omega))⟩
    · intro fuel enough
      simp [action,branch,tested,choice,r,d,done]
    exact current.transfer arr stable (by omega) (by intros; omega)

end Makoto.S1.Weighted
