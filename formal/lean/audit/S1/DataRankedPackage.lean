import DataRankedScan
import DataPackageLaws

/-! A checked interpretation and goal table for the decoded Core.
    Specification recursion and executable recursion have separate
    checks. Package safety and termination use the ordinary call
    checker and every goal generated for each defined function. -/

namespace Makoto.S1.Raw.Full.Goal.Ranked
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
open Package

variable {p : Program} {u : Plan} {α : Type} {r : Replay α} {d : Defined.Derivation}
    {fuel : Nat} {bytes : List UInt8} {rows : List (List α)}

def AllGoals (p : Program) : Prop :=
  ∀ [m : Meaning], Follows p m → Settled p

def Correct (p : Program) : Prop :=
  (∃ m, Follows p m) ∧
    (∀ M N, Follows p M → Follows p N → ∀ i args, i < p.specFns.length →
      @Meaning.value M i args = @Meaning.value N i args ∧
      @Meaning.truth M i args = @Meaning.truth N i args) ∧
    ∀ [m : Meaning], Follows p m → Package.Correct p

theorem allGoals {order : Order} (semantics : Controlled p order)
    (accepted : Calls.accepts handed p = true) (levels : layered p = true)
    (goals : AllGoals p) : Correct p :=
  ⟨⟨_,follows semantics⟩,fun _ _ => unique semantics,
    fun follow => correctOfSettled accepted levels (goals follow)⟩

def verifyAt (r : Replay α) (d : Defined.Derivation) (u : Plan)
    (fuel : Nat) (bytes : List UInt8) (rows : List (List α)) : Option Program := do
  let p ← decodeAt fuel bytes
  guard (recognized p u && Calls.accepts handed p && layered p && Defined.table r d p rows)
  return p

theorem correct (ok : verifyAt r d u fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ AllGoals p ∧ Correct p := by
  simp only [verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨q,read,_,passed,rfl⟩ := ok
  simp [guard] at passed
  obtain ⟨scan,accepted,levels,proofs⟩ := passed
  have settled : AllGoals q := fun follows => Defined.complete follows proofs
  exact ⟨uniqueAt read,settled,allGoals (controlled scan) accepted levels settled⟩

#print axioms allGoals
#print axioms correct
end Makoto.S1.Raw.Full.Goal.Ranked
