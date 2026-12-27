import HostFinite
import DataPackageLaws
import DataExampleFiles

/-! Apply the mixed theorem to the byte reader for production files
    and to the verifier that constructs a meaning for definitions. -/
namespace Makoto.S1.HostLive.Machine.VC.Finite
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4000000

def verifyFiles (bytes : Cert.Bytes) (rows : List (List Cert.Bytes)) : Option Schema.Program := do
  let p ← ExampleGoals.Scalar.verifyFiles bytes rows
  guard (NoHostBodies p)
  return p

theorem certified [Raw.Full.Goal.Meaning] {bytes : Cert.Bytes} {rows : List (List Cert.Bytes)}
    {p : Schema.Program} (ok : verifyFiles bytes rows = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧
    ExampleGoals.Scalar.Verified p ∧ p.specFns = [] ∧ p.lemmas = [] ∧
    Package.Correct p ∧ settled conditions p ∧ settled satisfies p := by
  simp only [verifyFiles,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at ok
  obtain ⟨q,read,_,decl,rfl⟩ := ok
  obtain ⟨unique,valid,examples,specs,lemmas⟩ := ExampleGoals.Scalar.filesCorrect read
  have goals := generated decl valid
  exact ⟨unique,examples,specs,lemmas,valid,goals,sound goals⟩

theorem defined {α : Type} {r : Package.Replay α} {d : Package.Defined.Derivation}
    {fuel : Nat} {level : Nat → Nat} {bytes : List UInt8} {rows : List (List α)}
    {p : Schema.Program} (decl : NoHostBodies p = true)
    (ok : Package.Defined.verifyAt r d level fuel bytes rows = some p) :
    (∀ q, Raw.Represents bytes q ↔ q = p) ∧ (∃ m, Follows p m) ∧
      ∀ m, Follows p m → @Package.Correct m p ∧ @settled m conditions p ∧
        @settled m satisfies p := by
  obtain ⟨unique,existsM,valid⟩ := Package.Defined.correct ok
  refine ⟨unique,existsM,fun m eqs => ?_⟩
  letI : Raw.Full.Goal.Meaning := m
  have goals := generated decl (valid m eqs)
  exact ⟨valid m eqs,goals,sound goals⟩

#print axioms certified
#print axioms defined
end Makoto.S1.HostLive.Machine.VC.Finite
