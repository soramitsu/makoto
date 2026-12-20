import NestRunShort
import GridRunCountdown

/-! Both arms reuse the allocator and mixed-call proof. The option
and box slots lie after the loop locals and both checked byte loads. -/
namespace Makoto.S1.Nest
open Forest (Roots Action effect)
open Grid (Counters Ready Complete)

def Shape.gap (q : Shape) := 11 + 4*q.layers.length + q.extraSlots

def Shape.action (q : Shape) (oracle : Heap.Oracle) : Action :=
  let r := q.sizes.length
  let d := q.layers.length
  q.branch (step q.yes oracle r d (r+11+4*d+q.extraSlots) (9+6*d+q.extraSites))
    (step q.no oracle r d (r+25+4*d+q.extraSlots) (21+6*d+q.extraSites))

variable {q : Shape} {s : Frame} {a : Roots} {x : Int} {oracle : Heap.Oracle}
  {last sum cursor : Nat}

theorem Shape.branch_ok (bounded : q.Bounded) (fit : q.Fits last sum)
    (ready : Ready q.sizes s a x q.gap)
    (idx : Counters s (q.sizes.length+4*q.layers.length-3) last sum) (small : Ty.u8.Fits x) :
    Complete q.sizes oracle x (q.sizes.length+4*q.layers.length+4) 0
      (fun _ => q.action oracle) [(0,(q.pick last sum a).atPoint last sum)] s cursor a q.gap := by
  let r := q.sizes.length
  let d := q.layers.length
  obtain ⟨t,tested,stored,change⟩ := q.test_ok bounded fit ready.base idx
  unfold gap at ready ⊢
  obtain ⟨tiny,_,_,nonempty,_,_,_,_,yes,no,_⟩ := bounded
  have pos := List.length_pos_iff.mpr nonempty
  have current := ready.transfer stored change (by omega) (by intros; omega)
  have pair := idx.keep change (by omega) (by omega)
  cases choice : q.takeYes last sum a
  · obtain ⟨out,done,arr,stable⟩ :=
      Grid.Call.step_ok (21+6*d+q.extraSites) oracle cursor stored pair current.arg small
        (by omega) (by omega) tiny no fit.2.2.2.1
        (current.free (r+25+4*d+q.extraSlots) (by omega))
    change step q.no oracle r d (r+25+4*d+q.extraSlots) (21+6*d+q.extraSites) t cursor = some (out,cursor+1) at done
    refine ⟨out,?_,?_,(change.widen (by omega) (by omega)).trans
      (stable.widen (by omega) (by omega))⟩
    · intro fuel enough
      simp [action,branch,tested,choice,r,d,done]
    · simp only [pick,choice,Bool.false_eq_true,if_false,effect]
      exact current.transfer arr stable (by omega) (by intros; omega)
  · obtain ⟨out,done,arr,stable⟩ :=
      Grid.Call.step_ok (9+6*d+q.extraSites) oracle cursor stored pair current.arg small
        (by omega) (by omega) tiny yes fit.2.2.1
        (current.free (r+11+4*d+q.extraSlots) (by omega))
    change step q.yes oracle r d (r+11+4*d+q.extraSlots) (9+6*d+q.extraSites) t cursor = some (out,cursor+1) at done
    refine ⟨out,?_,?_,(change.widen (by omega) (by omega)).trans
      (stable.widen (by omega) (by omega))⟩
    · intro fuel enough
      simp [action,branch,tested,choice,r,d,done]
    · simp only [pick,choice,if_true,effect]
      exact current.transfer arr stable (by omega) (by intros; omega)

end Makoto.S1.Nest
