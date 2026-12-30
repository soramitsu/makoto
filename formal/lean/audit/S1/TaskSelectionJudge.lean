import TaskSelectionTurns

/-! Check every enabled move, including both allocator decisions.
    A blocked pool, a fault and a running state at the bound fail.
    A missing answer list leaves the question unresolved. -/
namespace Makoto.S1.Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {s out : State Q V F} {r : Pool Q V} {q : Q} {i t n : Nat}
    {a : Action Q V F}
variable {b : Answers Q V F} {xs : List (State Q V F)}

def every {α : Type} (visit : α → Option Bool) : List α → Option Bool
  | [] => some true
  | x::xs => do
    let h ← visit x
    let t ← every visit xs
    return h && t

omit [DecidableEq V] in
theorem allTrue {α : Type} {ys : List α} {visit : α → Option Bool} :
    every visit ys = some true ↔ ∀ y ∈ ys, visit y = some true := by
  induction ys with
  | nil => simp [every]
  | cons x xs ih =>
    rw [List.forall_mem_cons,← ih]
    simp only [every,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Bool.and_eq_true]
    constructor
    · rintro ⟨_,left,_,right,rfl,rfl⟩
      exact ⟨left,right⟩
    · rintro ⟨left,right⟩
      exact ⟨_,left,_,right,rfl,rfl⟩

def judge (m : Machine Q V F) (b : Answers Q V F) (test : V → Bool) :
    Nat → State Q V F → Option Bool
  | _,.exit v => some (test v)
  | _,.fault _ => some false
  | 0,.running _ => some false
  | n+1,.running r => do
    let next ← turns m b r (List.range r.tasks.next)
    if next.isEmpty then return false
    every (judge m b test n) next

variable {test : V → Bool}

theorem accepted (ok : Exact m b) (finite : Bounded s)
    (yes : judge m b test n s = some true) :
    Bound.finishes m (fun v => test v = true) n s := by
  induction n generalizing s with
  | zero =>
    cases s <;> simp [judge,Bound.finishes] at yes ⊢
    exact yes
  | succ n ih =>
    cases s with
    | exit => exact Option.some.inj yes
    | fault => simp [judge] at yes
    | running r =>
      simp only [judge,Option.bind_eq_bind,Option.bind_eq_some_iff] at yes
      obtain ⟨xs,made,all⟩ := yes
      have steps := fun y => successors (out := y) ok finite made
      cases xs with
      | nil => simp at all
      | cons x xs =>
        refine ⟨⟨x,(steps x).mp (.head _)⟩,?_⟩
        intro y go
        exact ih (preserve finite go) (allTrue.mp all y ((steps y).mpr go))

#print axioms allTrue
#print axioms accepted
end Makoto.S1.Tasks.Selection.Terminal.Search
