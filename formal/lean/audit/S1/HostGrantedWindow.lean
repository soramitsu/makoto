import HostPayloadSettled

/-! Check the lifetime of the shared cells up to an arbitrary number
    of dispatches. A running pool at the horizon must still account
    for every reference. Earlier exits require the original return
    check and a complete sweep. A missing reply never counts as a
    terminal state. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep.Window
open Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {Q V F : Type} {a r : Tasks.Pool Q V} {policy : Policy Q V} {o : Heap.Oracle}
    {m : Tasks.Machine Q V F} {b : Answers Q V F} {test : V → Bool}
    {s t u : State} {x y : Tasks.State Q V F} {q : Q} {root n k : Nat} {v : V}

def check (m : Tasks.Machine Q V F) (b : Answers Q V F) (policy : Policy Q V)
    (o : Heap.Oracle) (test : V → Bool) : Nat → Tasks.State Q V F → State → Bool
  | _,.exit v,t => test v && (policy.view.result v).isEmpty && t.cells.isEmpty
  | _,.fault _,_ => false
  | 0,.running r,s => Payload.Inventory.balanced policy.view policy.read r s.refs
  | n+1,.running r,s =>
    match turns m b r (List.range r.tasks.next) with
    | none => false
    | some xs => Payload.Inventory.balanced policy.view policy.read r s.refs &&
        !xs.isEmpty && xs.all fun y => (after policy o s r y).any (check m b policy o test n y)

theorem accounting (good : Good s) (yes : check m b policy o test n (.running r) s = true) :
    Payload.Holds policy.view policy.read s r := by
  apply (Payload.Inventory.aligned good).mp
  cases n with
  | zero => exact yes
  | succ =>
    rw [check] at yes
    split at yes <;> try contradiction
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).1

variable [DecidableEq V]

theorem permitted (ok : Exact m b) (finite : Bounded (.running r : Tasks.State Q V F))
    (yes : check m b policy o test (n+1) (.running r) s = true) :
    (∃ y, Tasks.Step m (.running r) y) ∧
    ∀ y, Tasks.Step m (.running r) y →
      ∃ t, after policy o s r y = some t ∧ check m b policy o test n y t = true := by
  rw [check] at yes
  split at yes <;> try contradiction
  rename_i xs made
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,Option.any_eq_true] at yes
  refine ⟨?_,fun y go => yes.2 y ((successors ok finite made).mpr go)⟩
  cases xs with
  | nil => exact False.elim (Bool.noConfusion yes.1.2)
  | cons x xs => exact ⟨x,(successors ok finite made).mp (.head _)⟩

theorem required (ok : Exact m b) (finite : Bounded x) (good : Good s)
    (yes : Sweep.check m b policy o test n x s = true) :
    check m b policy o test n x s = true := by
  induction n generalizing x s with
  | zero =>
    cases x with
    | running | fault => contradiction
    | exit => exact yes
  | succ n ih =>
    cases x with
    | fault => contradiction
    | exit => exact yes
    | running r =>
      obtain ⟨counts,xs,made,nonempty,next⟩ := Sweep.split yes
      rw [check,made]
      simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,Option.any_eq_true]
      refine ⟨⟨counts,by cases xs <;> first | rfl | contradiction⟩,?_⟩
      intro y mem
      obtain ⟨t,step,h⟩ := next y mem
      refine ⟨t,step,ih (Tasks.Selection.Terminal.Search.preserve finite ((successors ok finite made).mp mem)) ?_ h⟩
      cases y with
      | running => exact (kept good step).1
      | fault => contradiction
      | exit =>
        simp only [after] at step
        split at step
        · exact (ledger good step).1.1
        contradiction

#print axioms accounting
#print axioms permitted
#print axioms required
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep.Window
