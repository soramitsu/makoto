import TaskSelectionVerdict

/-! Exact finite responses at every reachable frame ensure that the
    decision procedure gives an answer at every transition budget. -/
namespace Makoto.S1.Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {s out : State Q V F} {r : Pool Q V} {q : Q} {i t n : Nat}
    {a : Action Q V F}
variable {b : Answers Q V F} {xs : List (State Q V F)}

omit [DecidableEq V] in
theorem allDecided {α : Type} {ys : List α} {visit : α → Option Bool}
    (h : ∀ y ∈ ys, ∃ v, visit y = some v) :
    ∃ answer, every visit ys = some answer := by
  induction ys with
  | nil => exact ⟨true,rfl⟩
  | cons x xs ih =>
    obtain ⟨⟨a,current⟩,rest⟩ := List.forall_mem_cons.mp h
    obtain ⟨v,other⟩ := ih rest
    exact ⟨a && v,by simp [every,current,other]⟩

def Supports (m : Machine Q V F) (b : Answers Q V F) (r : Pool Q V) :=
  ∀ i t q, r.tasks.read i = some (.live t q) →
    ∃ xs, alternatives m b r i t q (m.dispatch q) = some xs

omit [DecidableEq V] in
theorem available (all : Supports m b r) (ids : List Nat) :
    ∃ xs, turns m b r ids = some xs := by
  induction ids with
  | nil => exact ⟨[],rfl⟩
  | cons i ids ih =>
    obtain ⟨rest,more⟩ := ih
    simp only [turns,more,Option.bind_eq_bind,Option.bind_some]
    cases eq : r.tasks.read i with
    | none => exact ⟨rest,rfl⟩
    | some item =>
      cases item with
      | done => exact ⟨rest,rfl⟩
      | live t q =>
        obtain ⟨xs,got⟩ := all i t q eq
        exact ⟨xs ++ rest,by simp [got]⟩

theorem total (ok : Exact m b) (initial : Bounded s)
    (all : ∀ r, Reachable m s (.running r) → Supports m b r) (test : V → Bool) (n : Nat) :
    ∃ flag, judge m b test n s = some flag := by
  suffices ∀ x, Reachable m s x → Bounded x → ∃ v, judge m b test n x = some v from
    this s .refl initial
  induction n with
  | zero => intro x _ _; cases x <;> exact ⟨_,rfl⟩
  | succ n ih =>
    intro x prior finite
    cases x with
    | exit | fault => exact ⟨_,rfl⟩
    | running r =>
      obtain ⟨xs,found⟩ := available (all r prior) (List.range r.tasks.next)
      rw [judge,found]
      cases xs with
      | nil => exact ⟨false,rfl⟩
      | cons y ys =>
        apply allDecided (ys := y::ys)
        intro z mem
        have go := (successors ok finite found).mp mem
        exact ih z (.step prior go) (preserve finite go)

#print axioms allDecided
#print axioms available
#print axioms total
end Makoto.S1.Tasks.Selection.Terminal.Search
