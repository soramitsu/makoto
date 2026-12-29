import ValidatorBridgeStack
import ValidatorBridgePackage

/-! The ordinary package theorem with an execution of the iterative
    graph check instead of an assumed rank or a separate level search. -/
namespace Makoto.S1.ValidatorBridge.Stack
open Schema Raw Raw.Full Raw.Full.Goal
set_option autoImplicit false

variable {α : Type} {r : Package.Replay α} {bytes : List UInt8} {fuel : Nat}
  {rows : List (List α)} {p : Schema.Program}

theorem package_iff : verifyAt r fuel bytes rows = some p ↔
    decodeAt fuel bytes = some p ∧ Calls.accepts handed p = true ∧
    Run (graph p) (start (graph p)) .success ∧ Package.table r p rows = true := by
  simp only [verifyAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,success_iff,← show check p = (traverse (graph p)).isSome from rfl]
  constructor
  · rintro ⟨q,read,_,guarded,rfl⟩
    exact ⟨read,by simpa [guard] using guarded⟩
  · rintro ⟨read,calls,order,table⟩
    exact ⟨p,read,(),by simp [guard,calls,order,table],rfl⟩

theorem package [Meaning] (read : decodeAt fuel bytes = some p)
    (calls : Calls.accepts handed p = true) (order : Run (graph p) (start (graph p)) .success)
    (table : Package.table r p rows = true) :
    (∀ q, Represents bytes q ↔ q = p) ∧ Package.Correct p :=
  correct (package_iff.mpr ⟨read,calls,order,table⟩)

#print axioms package_iff
#print axioms package
end Makoto.S1.ValidatorBridge.Stack
