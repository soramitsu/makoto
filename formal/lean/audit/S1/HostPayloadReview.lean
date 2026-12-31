import HostPayloadVacant

/-! At a return, a result with the right count does not entitle
    the parent to abandon a worker or a cell. Inspect the source
    of the exit step as well as the returned list. -/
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

def last (a : Tasks.Pool Q V) : Tasks.State Q V F → Bool
  | .exit _ => vacant a
  | _ => true

def review (m : Tasks.Machine Q V F) (b : Answers Q V F) (view : View Q V)
    (read : Tasks.Cell V → List Nat) (refs : List Nat) (test : V → Bool) :
    Nat → Tasks.State Q V F → Bool
  | _,.exit result => test result && decide (refs.Perm (view.result result))
  | _,.fault _ => false
  | 0,.running _ => false
  | n+1,.running a =>
    match turns m b a (List.range a.tasks.next) with
    | none => false
    | some xs => balanced view read a refs && !xs.isEmpty &&
        xs.all fun y => last a y && review m b view read refs test n y

omit [DecidableEq V] in
theorem split (yes : review m b view read refs test (n+1) (.running a) = true) :
    balanced view read a refs = true ∧
    ∃ xs, turns m b a (List.range a.tasks.next) = some xs ∧ xs ≠ [] ∧
      ∀ y ∈ xs, last a y = true ∧ review m b view read refs test n y = true := by
  rw [review] at yes
  cases h : turns m b a (List.range a.tasks.next) with
  | none => simp [h] at yes
  | some xs =>
    rw [h] at yes
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at yes
    exact ⟨yes.1.1,xs,rfl,fun eq => by subst xs; simp at yes,yes.2⟩

theorem fired (ok : Exact m b) (finite : Bounded (.running a : Tasks.State Q V F))
    (yes : review m b view read refs test (n+1) (.running a) = true) :
    (∃ y, Tasks.Step m (.running a) y) ∧
    ∀ y, Tasks.Step m (.running a) y →
      last a y = true ∧ review m b view read refs test n y = true := by
  obtain ⟨_,xs,made,ne,each⟩ := split yes
  refine ⟨?_,fun y go => each y ((successors ok finite made).mpr go)⟩
  cases xs with
  | nil => contradiction
  | cons x xs => exact ⟨x,(successors ok finite made).mp (.head _)⟩

theorem finishes (ok : Exact m b) (finite : Bounded x)
    (yes : review m b view read refs test n x = true) :
    Tasks.Bound.finishes m (fun z => test z = true ∧ refs.Perm (view.result z)) n x := by
  induction n generalizing x with
  | zero =>
    cases x <;> simp [review] at yes
    exact yes
  | succ n ih =>
    cases x with
    | exit => simp [review] at yes; exact yes
    | fault => simp [review] at yes
    | running a =>
      obtain ⟨progress,each⟩ := fired ok finite yes
      exact ⟨progress,fun y go => ih (Tasks.Selection.Terminal.Search.preserve finite go) (each y go).2⟩

#print axioms split
#print axioms fired
#print axioms finishes
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Inventory
