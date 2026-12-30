import DataRankedFiniteFill

/-! A full package check must leave no equation open. The proof
    uses one interpretation to rule out vacuity and verifies package
    correctness under every interpretation satisfying the equations. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
open Schema Package
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {p : Program} {u : Plan} {α : Type} {r : Replay α} {d : Defined.Derivation}
    {fuel : Nat} {bytes : List UInt8} {rows : List (List α)}

def complete (p : Program) (u : Plan) : Bool := check p (fun _ => false) u

theorem modeled (ok : complete p u = true) : ∃ M, Follows p M := by
  obtain ⟨M,holds,_⟩ := existsMeaning ok empty
  exact ⟨M,fun i f xs hit => holds i f xs hit rfl⟩

def verifyAt (r : Replay α) (d : Defined.Derivation) (u : Plan)
    (fuel : Nat) (bytes : List UInt8) (rows : List (List α)) : Option Program := do
  let p ← decodeAt fuel bytes
  guard (complete p u && Calls.accepts handed p && layered p && Defined.table r d p rows)
  return p

theorem correct (ok : verifyAt r d u fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ AllGoals p ∧
      (∃ M, Follows p M) ∧ ∀ [M : Meaning], Follows p M → Package.Correct p := by
  simp only [verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨q,read,_,passed,rfl⟩ := ok
  simp [guard] at passed
  obtain ⟨scan,called,levels,proofs⟩ := passed
  have valid : AllGoals q := fun follows => Defined.complete follows proofs
  exact ⟨uniqueAt read,valid,modeled scan,
    fun follow => correctOfSettled called levels (valid follow)⟩

#print axioms modeled
#print axioms correct
end Makoto.S1.Raw.Full.Goal.Ranked.FiniteChain
