import DataRankedAbsorbFill
import DataRankedIntervalModel

/-! Supply both helper layers and the interval recurrences before
    solving all previously supported families. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.Interval
open Schema Package
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def check : Supply.Check := Supply.add Absorb.check known

theorem sound : Supply.Sound check := Supply.merge Absorb.sound model inside supplied

variable {p : Program} {u : Plan} {pending : Nat → Bool}

theorem existsMeaning (ok : check p pending u = true) : Supply.Solvable p pending :=
  sound ok

def complete (p : Program) (u : Plan) : Bool := Supply.complete check p u

theorem modeled (ok : complete p u = true) : ∃ M, Follows p M :=
  Supply.modeled sound ok

variable {α : Type} {r : Replay α} {d : Defined.Derivation}
    {fuel : Nat} {bytes : List UInt8} {rows : List (List α)}

def verifyAt (r : Replay α) (d : Defined.Derivation) (u : Plan)
    (fuel : Nat) (bytes : List UInt8) (rows : List (List α)) : Option Program :=
  Supply.verifyAt check r d u fuel bytes rows

theorem correct (ok : verifyAt r d u fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ AllGoals p ∧
      (∃ M, Follows p M) ∧ ∀ [M : Meaning], Follows p M → Package.Correct p :=
  Supply.correct sound ok

#print axioms existsMeaning
#print axioms modeled
#print axioms correct
end Makoto.S1.Raw.Full.Goal.Ranked.Interval
