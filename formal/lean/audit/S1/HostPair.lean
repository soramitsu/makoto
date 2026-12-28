import HostPairRows
import HostArrayExamples

namespace Makoto.S1.Raw.Full.Goal.PairRows
set_option autoImplicit false

def verify (bs : Cert.Bytes) (proofs : List (List ArrayRecipe.Recipe) := rows) : Option Schema.Program := do
  let p ← ArrayRecipe.verify bs proofs
  guard (ArrayExamples.declarations p)
  return p

theorem certified [Meaning] {bs : Cert.Bytes} {p : Schema.Program} {proofs : List (List ArrayRecipe.Recipe)} (ok : verify bs proofs = some p) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ ExampleGoals.Scalar.Verified p ∧
      ∀ next, HostReserve.VC.Package.AllGoals p next ∧ HostReserve.VC.Package.Correct p next := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨q,run,_,decl,rfl⟩ := ok
  obtain ⟨bytes,heap⟩ := ArrayRecipe.certified run
  exact ⟨bytes,ArrayExamples.verified decl,heap⟩

end Makoto.S1.Raw.Full.Goal.PairRows
