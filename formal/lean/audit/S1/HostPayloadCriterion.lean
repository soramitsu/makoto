import HostPayloadTracked
import TaskSelectionTotal

/-! For a complete answer table, no resource-safe run satisfying
    the edge policy is lost at the same depth. A failed annotation
    blocks the review even if the returned value alone is correct. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {s t u : State} {order : List Nat} {i : Nat}

open Tasks.Selection.Terminal.Search
variable {Q V F : Type} {a z : Tasks.Pool Q V} {policy : Policy Q V} {o : Heap.Oracle}
    {m : Tasks.Machine Q V F} {b : Answers Q V F} {test : V → Bool}
    {x y : Tasks.State Q V F} {q : Q} {root n : Nat} {v : V}

variable [DecidableEq V]

theorem required (ok : Exact m b)
    (support : ∀ r, Tasks.Reachable m (Tasks.initial root q) (.running r) →
      Tasks.Selection.Terminal.Search.Supports m b r)
    (safe : Safe m policy o test n root q s) :
    check m b policy o test n (Tasks.initial root q) s = true := by
  suffices ∀ k r t, Track m policy o root q s (.running r) t →
      Tasks.Bound.finishes m (fun z => test z = true) k (.running r) →
      check m b policy o test k (.running r) t = true from this n _ s .start safe.ends
  intro k
  induction k with
  | zero => intro r t path done; contradiction
  | succ k ih =>
    intro r t path done
    have prior := project path
    obtain ⟨ys,made⟩ := available (support r prior) (List.range r.tasks.next)
    have reach := fun z => successors (out := z) ok (bounded prior) made
    obtain ⟨⟨z,go⟩,rest⟩ := done
    have mem := (reach z).mpr go
    have ne : ys.isEmpty = false := by cases ys <;> simp_all only [List.not_mem_nil,List.isEmpty_cons]
    rw [check,made]
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,Option.any_eq_true]
    have live := safe.live r t path
    refine ⟨⟨Payload.Inventory.counted.mpr live.counts,ne⟩,?_⟩
    intro y hy
    have step' := (reach y).mp hy
    obtain ⟨u,op⟩ := safe.progress r t y path step'
    refine ⟨u,op,?_⟩
    cases y with
    | fault => contradiction
    | running => exact ih _ u (.next path step' op) (rest _ step')
    | exit v =>
      obtain ⟨permit,empty,pass,paid⟩ := safe.done r t v path step'
      obtain ⟨w,complete,closed,_⟩ := paid t.roots (.refl _)
      rw [after,if_pos ((allowed prior).mpr permit),complete] at op
      cases op
      simp [check,empty,pass,closed.clear]

theorem decision (ok : Exact m b) (good : Good s)
    (support : ∀ r, Tasks.Reachable m (Tasks.initial root q) (.running r) →
      Tasks.Selection.Terminal.Search.Supports m b r) :
    check m b policy o test n (Tasks.initial root q) s = true ↔ Safe m policy o test n root q s :=
  ⟨sound ok good,required ok support⟩

#print axioms required
#print axioms decision
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep
