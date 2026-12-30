import TaskSelectionAlternatives

/-! The scheduler may pick any live thread. A blocked join contributes
    no successors. Missing oracle support interrupts the whole traversal. -/
namespace Makoto.S1.Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {Q V F : Type} [DecidableEq V] {m : Machine Q V F}
    {s out : State Q V F} {r : Pool Q V} {q : Q} {i t n : Nat}
    {a : Action Q V F}
variable {b : Answers Q V F} {xs : List (State Q V F)}

def turns (m : Machine Q V F) (b : Answers Q V F) (r : Pool Q V) :
    List Nat → Option (List (State Q V F))
  | [] => some []
  | i::is => do
    let rest ← turns m b r is
    match r.tasks.read i with
    | some (.live tag frame) =>
      let first ← alternatives m b r i tag frame (m.dispatch frame)
      return first ++ rest
    | _ => return rest

def FiresAt (m : Machine Q V F) (r : Pool Q V) (i : Nat) (out : State Q V F) :=
  ∃ tag frame, r.tasks.read i = some (.live tag frame) ∧ Fire m r i tag (m.dispatch frame) out

theorem collected {ids : List Nat} (ok : Exact m b) (made : turns m b r ids = some xs) :
    out ∈ xs ↔ ∃ i ∈ ids, FiresAt m r i out := by
  induction ids generalizing xs with
  | nil => cases made; simp
  | cons i is ih =>
    simp only [turns,Option.bind_eq_bind,Option.bind_eq_some_iff] at made
    obtain ⟨rest,other,made⟩ := made
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]
    cases slot : r.tasks.read i with
    | none =>
      rw [slot] at made
      cases made
      simpa [FiresAt,slot] using (ih other)
    | some th =>
      cases th with
      | done =>
        rw [slot] at made
        cases made
        simpa [FiresAt,slot] using (ih other)
      | live tag frame =>
        simp only [slot,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq] at made
        obtain ⟨left,made,rfl⟩ := made
        rw [List.mem_append,exactAt ok rfl made,ih other]
        simp [FiresAt,slot,and_assoc]

theorem successors (ok : Exact m b) (finite : Bounded (.running r : State Q V F))
    (made : turns m b r (List.range r.tasks.next) = some xs) :
    out ∈ xs ↔ Step m (.running r) out := by
  rw [collected ok made]
  constructor
  · rintro ⟨_,_,_,_,active,go⟩
    exact .schedule active go
  · intro go
    cases go with
    | schedule active run =>
      exact ⟨_,List.mem_range.mpr (finite.2 _ _ active).1.2,_,_,active,run⟩

#print axioms collected
#print axioms successors
end Makoto.S1.Tasks.Selection.Terminal.Search
