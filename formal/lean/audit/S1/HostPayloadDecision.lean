import HostPayloadAudit
import TaskSelectionTotal

/-! If every reached instruction has a complete response list, the
    finite check is exact. A missing list can prevent acceptance even
    for a machine with safe executions. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Inventory
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

variable {Q V F : Type} {view : View Q V} {s : SharedHeap.State}
    {read : Tasks.Cell V → List Nat} {a : Tasks.Pool Q V} {refs : List Nat}
    {q : Q} {m : Tasks.Machine Q V F} {root n : Nat}

variable [DecidableEq V] {x y : Tasks.State Q V F} {b : Answers Q V F}
    {test : V → Bool} {v : V}

theorem required (ok : Exact m b)
    (answers : ∀ r, Tasks.Reachable m (Tasks.initial root q) (.running r) → Tasks.Selection.Terminal.Search.Supports m b r)
    (evidence : Correct m view read s test n root q) :
    review m b view read s.refs test n (Tasks.initial root q) = true := by
  suffices ∀ k x, Tasks.Reachable m (Tasks.initial root q) x →
      Tasks.Bound.finishes m (fun z => test z = true ∧ s.refs.Perm (view.result z)) k x →
      review m b view read s.refs test k x = true from this n _ .refl evidence.1
  intro k
  induction k with
  | zero =>
    intro x prior done
    cases x with
    | fault | running => contradiction
    | exit => simp only [review,Bool.and_eq_true,decide_eq_true_eq]; exact done
  | succ k ih =>
    intro x prior done
    cases x with
    | exit => simp only [review,Bool.and_eq_true,decide_eq_true_eq]; exact done
    | fault => contradiction
    | running a =>
      obtain ⟨held,ret⟩ := evidence.2 a prior
      obtain ⟨ys,made⟩ := available (answers a prior) (List.range a.tasks.next)
      have reach := fun z => successors (out := z) ok (bounded prior) made
      obtain ⟨⟨z,step⟩,rest⟩ := done
      have mem := (reach z).mpr step
      have ne : ys.isEmpty = false := by cases ys <;> simp_all only [List.not_mem_nil,List.isEmpty_cons]
      rw [review,made]
      simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
      refine ⟨⟨counted.mpr held.counts,ne⟩,?_⟩
      intro y hy
      have step' := (reach y).mp hy
      refine ⟨?_,ih y (.step prior step') (rest y step')⟩
      cases y with
      | running | fault => rfl
      | exit v => exact (clean prior).mpr (ret v step')

theorem decision (ok : Exact m b) (good : Good s)
    (answers : ∀ r, Tasks.Reachable m (Tasks.initial root q) (.running r) → Tasks.Selection.Terminal.Search.Supports m b r) :
    review m b view read s.refs test n (Tasks.initial root q) = true ↔
      Correct m view read s test n root q :=
  ⟨sound ok good,required ok answers⟩

#print axioms required
#print axioms decision
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Inventory
