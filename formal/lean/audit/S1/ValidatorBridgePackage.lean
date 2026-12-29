import ValidatorBridgeLevel
import DataPackage

/-! A single byte check using the validator's function-graph model in
    place of iterating levels. It reuses the existing evidence table and
    the call checker. Every success is an existing package success with
    the same program, decoder fuel and evidence. -/
namespace Makoto.S1.ValidatorBridge
open Schema Raw Raw.Full Raw.Full.Goal
set_option autoImplicit false

variable {α : Type} (r : Package.Replay α)

def verifyAt (fuel : Nat) (bytes : List UInt8) (rows : List (List α)) : Option Schema.Program := do
  let p ← decodeAt fuel bytes
  guard (Calls.accepts handed p && check p && Package.table r p rows)
  return p

abbrev verify (bytes : List UInt8) := verifyAt r (bytes.length+1) bytes

variable {r} {bytes : List UInt8} {fuel : Nat} {rows : List (List α)} {p : Schema.Program}

theorem verify_iff : verifyAt r fuel bytes rows = some p ↔
    Package.verifyAt r fuel bytes rows = some p ∧ check p = true := by
  simp only [verifyAt,Package.verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨q,read,_,guarded,rfl⟩
    simp [guard] at guarded
    obtain ⟨calls,order,table⟩ := guarded
    exact ⟨⟨q,read,(),by simp [guard,calls,accepted order,table],rfl⟩,order⟩
  · rintro ⟨⟨q,read,_,guarded,rfl⟩,order⟩
    simp [guard] at guarded
    obtain ⟨calls,_,table⟩ := guarded
    exact ⟨q,read,(),by simp [guard,calls,order,table],rfl⟩

/-- The exact source program is unique. All admissible entries with
    true preconditions satisfy their contracts for every input stream.
    Functions requiring termination also finish with sufficient resources. -/
theorem correct [Meaning] (ok : verifyAt r fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ Package.Correct p :=
  Package.correct (verify_iff.mp ok).1

#print axioms verify_iff
#print axioms correct

end Makoto.S1.ValidatorBridge
