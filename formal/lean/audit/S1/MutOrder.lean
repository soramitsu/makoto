import FlowGeneral
import OwnedTransfer

/-! The caller's priority allows jumps to a different procedure. A
recursive edge instead compares two entry states at one fixed rank. -/
namespace Makoto.S1.Mutable
open Bridge

def callsBelow (priority : Nat → Nat) (rank : Nat → List Formula) : Order (Nat × State) where
  less child caller := priority child.1 < priority caller.1 ∨
    (child.1 = caller.1 ∧ (order (rank caller.1)).less child.2 caller.2)
  wf := by
    apply WellFounded.intro
    rintro ⟨i,s⟩
    generalize level : priority i = n
    induction n using Nat.strongRecOn generalizing i s with
    | ind n prev =>
      induction s using (order (rank i)).wf.induction with
      | h s earlier =>
        constructor
        rintro ⟨j,t⟩ (lt | ⟨same,lt⟩)
        · change priority j < priority i at lt
          exact prev _ (level ▸ lt) j t rfl
        · change j = i at same
          subst j
          exact earlier t lt

variable {priority : Nat → Nat} {rank : Nat → List Formula} {i j : Nat} {s t : State}

theorem earlier_call (lt : priority j < priority i) :
    (callsBelow priority rank).less (j,t) (i,s) := .inl lt

theorem recursive_call :
    (callsBelow priority rank).less (i,t) (i,s) ↔
      Tuple.Less (rankValues t (rank i)) (rankValues s (rank i)) := by
  simp [callsBelow,order]

end Makoto.S1.Mutable
