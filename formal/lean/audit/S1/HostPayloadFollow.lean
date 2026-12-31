import HostPayloadAdjust

/-! Check the inventory along every scheduled branch. The sweep is
    computed at the final transition, without changing Tasks.Step.
    A result exporting a handle needs a different ownership rule. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {s t u : State} {order : List Nat} {i : Nat}

open Tasks.Selection.Terminal.Search
variable {Q V F : Type} {a z : Tasks.Pool Q V} {policy : Policy Q V} {o : Heap.Oracle}
    {m : Tasks.Machine Q V F} {b : Answers Q V F} {test : V → Bool}
    {x y : Tasks.State Q V F} {q : Q} {root n : Nat} {v : V}

def after (policy : Policy Q V) (o : Heap.Oracle) (s : State) (a : Tasks.Pool Q V) :
    Tasks.State Q V F → Option State
  | .fault _ => none
  | .running r => applyAll o s (policy.changes a r)
  | .exit _ => if ready policy a then run s s.roots else none

def check (m : Tasks.Machine Q V F) (b : Answers Q V F) (policy : Policy Q V)
    (o : Heap.Oracle) (test : V → Bool) : Nat → Tasks.State Q V F → State → Bool
  | _,.exit v,t => test v && (policy.view.result v).isEmpty && t.cells.isEmpty
  | _,.fault _,_ => false
  | 0,.running _,_ => false
  | n+1,.running r,s =>
    match turns m b r (List.range r.tasks.next) with
    | none => false
    | some xs => Payload.Inventory.balanced policy.view policy.read r s.refs &&
        !xs.isEmpty && xs.all fun y => (after policy o s r y).any (check m b policy o test n y)

theorem split (yes : check m b policy o test (n+1) (.running a) s = true) :
    Payload.Inventory.balanced policy.view policy.read a s.refs = true ∧
    ∃ xs, turns m b a (List.range a.tasks.next) = some xs ∧ xs ≠ [] ∧
      ∀ y ∈ xs, ∃ t, after policy o s a y = some t ∧ check m b policy o test n y t = true := by
  rw [check] at yes
  cases h : turns m b a (List.range a.tasks.next) with
  | none => simp [h] at yes
  | some xs =>
    rw [h] at yes
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,Option.any_eq_true] at yes
    exact ⟨yes.1.1,xs,rfl,fun eq => by subst xs; simp at yes,yes.2⟩

variable [DecidableEq V]

theorem fired (ok : Exact m b) (finite : Bounded (.running a : Tasks.State Q V F))
    (yes : check m b policy o test (n+1) (.running a) s = true) :
    (∃ y, Tasks.Step m (.running a) y) ∧
    ∀ y, Tasks.Step m (.running a) y →
      ∃ t, after policy o s a y = some t ∧ check m b policy o test n y t = true := by
  obtain ⟨_,xs,made,ne,each⟩ := split yes
  refine ⟨?_,fun y go => each y ((successors ok finite made).mpr go)⟩
  cases xs with
  | nil => contradiction
  | cons x xs => exact ⟨x,(successors ok finite made).mp (.head _)⟩

theorem finishes (ok : Exact m b) (finite : Bounded x)
    (yes : check m b policy o test n x s = true) :
    Tasks.Bound.finishes m (fun z => test z = true) n x := by
  induction n generalizing x s with
  | zero =>
    cases x <;> simp [check] at yes
    exact yes.1.1
  | succ n ih =>
    cases x with
    | exit => simp [check] at yes; exact yes.1.1
    | fault => simp [check] at yes
    | running a =>
      obtain ⟨progress,each⟩ := fired ok finite yes
      refine ⟨progress,fun y go => ?_⟩
      obtain ⟨_,_,next⟩ := each y go
      exact ih (Tasks.Selection.Terminal.Search.preserve finite go) next

#print axioms split
#print axioms fired
#print axioms finishes
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep
