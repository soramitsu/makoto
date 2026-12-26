import DataScalarExamples
import DataPackageFiles

namespace Makoto.S1.Raw.Full.Goal.ExampleGoals.Scalar
open Schema
set_option autoImplicit false

/-- Use the iterative packing operation when checking real certificate files. -/
def verifyFiles (bytes : Cert.Bytes) (rows : List (List Cert.Bytes)) : Option Program := do
  let p ← Package.verifyFiles bytes rows
  guard (declarations p)
  return p

theorem filesCorrect [Meaning] {bytes : Cert.Bytes} {rows : List (List Cert.Bytes)} {p : Program}
    (ok : verifyFiles bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ Package.Correct p ∧ Verified p ∧
    p.specFns = [] ∧ p.lemmas = [] := by
  unfold verifyFiles at ok
  rw [Package.filesEq] at ok
  exact correct (r := Package.files) (fuel := bytes.length + 1) (rows := rows) ok

#print axioms filesCorrect
end Makoto.S1.Raw.Full.Goal.ExampleGoals.Scalar
