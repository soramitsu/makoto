import DataRankedSequential

/-! Combine sequentially checked declarations, the positive group
    and ranked callers. The pending rows are supplied by the caller.
    Only complete coverage gives a full interpretation. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Sequential
open Schema Package
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def combine (test : Check) (n : Nat) (group later : Nat → Bool) : Supply.Check :=
  fun p pending u => ready test p pending n &&
    Positive.plan p (held pending n) group later u

variable {test : Check} {p : Program} {u : Plan} {n : Nat}
    {pending group later : Nat → Bool}

theorem joined (valid : Sound test) (n : Nat) (group later : Nat → Bool) :
    Supply.Sound (combine test n group later) := by
  intro p pending u ok
  obtain ⟨first,after⟩ := Bool.and_eq_true_iff.mp ok
  exact fill valid first (Positive.solve after)

def check (n : Nat) (group later : Nat → Bool) : Supply.Check :=
  combine accepts n group later

theorem solve (ok : check n group later p pending u = true) :
    Supply.Solvable p pending := joined sound n group later ok

theorem modeled (ok : Supply.complete (check n group later) p u = true) : ∃ M, Follows p M :=
  Supply.modeled (joined sound n group later) ok

variable {α : Type} {r : Replay α} {d : Defined.Derivation}
    {fuel : Nat} {bytes : List UInt8} {rows : List (List α)}

theorem correct (ok : Supply.verifyAt (check n group later) r d u fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ AllGoals p ∧
      (∃ M, Follows p M) ∧ ∀ [M : Meaning], Follows p M → Package.Correct p :=
  Supply.correct (joined sound n group later) ok

#print axioms joined
#print axioms solve
#print axioms modeled
#print axioms correct
end Makoto.S1.Raw.Full.Goal.Ranked.Sequential
