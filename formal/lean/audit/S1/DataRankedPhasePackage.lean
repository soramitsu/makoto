import DataRankedPhaseInfer
import DataRankedPackage

/-! The finite package theorem with phase inference. The witness
    table must meet the same row, executable call and layering checks.
    Correctness includes every model of the declarations. -/
namespace Makoto.S1.Raw.Full.Goal.Ranked.Phase
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Package

variable {p : Program} {u : Plan} {a : Nat → Nat} {α : Type} {r : Replay α}
    {d : Defined.Derivation} {n fuel : Nat} {bytes : List UInt8} {rows : List (List α)}

theorem allGoals (scan : check p (Search.infer p u n) n = true)
    (accepted : Calls.accepts handed p = true) (levels : layered p = true)
    (goals : AllGoals p) : Correct p :=
  Ranked.allGoals (controlled scan) accepted levels goals

def verifyAt (r : Replay α) (d : Defined.Derivation) (u : Plan)
    (n fuel : Nat) (bytes : List UInt8) (rows : List (List α)) : Option Program := do
  let p ← decodeAt fuel bytes
  guard (check p (Search.infer p u n) n && Calls.accepts handed p &&
    layered p && Defined.table r d p rows)
  return p

theorem exactTable : verifyAt r d u n fuel bytes rows = some p ↔
    decodeAt fuel bytes = some p ∧ (∃ a, check p ⟨u,a⟩ n = true) ∧
    Calls.accepts handed p = true ∧ layered p = true ∧ Defined.table r d p rows = true := by
  simp only [verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  simp [guard,Search.exactSearch]

theorem preserved (old : Ranked.verifyAt r d u fuel bytes rows = some p) (n : Nat) :
    verifyAt r d u n fuel bytes rows = some p := by
  simp only [Ranked.verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at old
  obtain ⟨q,read,_,passed,rfl⟩ := old
  simp [guard] at passed
  obtain ⟨scan,accepted,levels,proofs⟩ := passed
  exact exactTable.mpr ⟨read,⟨fun _ => 0,preserves scan n⟩,accepted,levels,proofs⟩

theorem correct (ok : verifyAt r d u n fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ AllGoals p ∧ Correct p := by
  obtain ⟨read,scan,accepted,levels,proofs⟩ := exactTable.mp ok
  have goals : AllGoals p := fun follow => Defined.complete follow proofs
  exact ⟨uniqueAt read,goals,allGoals (Search.exactSearch.mpr scan) accepted levels goals⟩

#print axioms allGoals
#print axioms exactTable
#print axioms preserved
#print axioms correct
end Makoto.S1.Raw.Full.Goal.Ranked.Phase
