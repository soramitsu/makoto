import DataPackage
import DataCertBounds

/-! A single package table can use direct and bounds receipts in any order. -/
namespace Makoto.S1.Raw.Full.Goal.Package
open Schema NativeProof Cert
set_option autoImplicit false

def bounds (k : DirectAffineGoal.Kernel) : Replay Bounds.Evidence where
  check := Bounds.covers k
  sound := fun ok => Bounds.certified k ok

theorem boundsRow {k : DirectAffineGoal.Kernel} (as : List Bounds.Evidence) (gs : List Obligation) :
    row (bounds k) as gs = Bounds.coversAll k as gs := by
  induction as generalizing gs with
  | nil => cases gs <;> rfl
  | cons a as ih =>
    cases gs with
    | nil => rfl
    | cons g gs => simp only [row, Bounds.coversAll, ih]; rfl

theorem boundsCorrect [Meaning] {k : DirectAffineGoal.Kernel} {p : Program} {fuel : Nat}
    {bytes : List UInt8} {rows : List (List Bounds.Evidence)}
    (ok : verifyAt (bounds k) fuel bytes rows = some p) :
    (∀ q, Represents bytes q ↔ q = p) ∧ Correct p :=
  correct ok

#print axioms bounds
#print axioms boundsRow
#print axioms boundsCorrect
end Makoto.S1.Raw.Full.Goal.Package
