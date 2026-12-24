import LoanLengthsAll

/-! Rerun semantic transport from the sixteen issued statements for
each published final-index release. The converse follows from applying
the actual write claim to an initialized pair of rows. -/
namespace Makoto.S1.Loans.Nested.Borrow.Lengths.Use
open Sequence Sequence.Certificates Sequence.Demo Fixture
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem necessary {k : Nat} (claims : Claims.Obligations k) : k < 6 :=
  let row : Row := ⟨0,1,2,3,4,5,6⟩
  (relay claims row row row row).small

theorem everyReceipt {k : Nat} {r : Release} (receipt : Issued k r.identities r.files) :
    k < 6 ∧ Sequence.Covers (atIndex k) ∧ Sequence.Entire (atIndex k) := by
  have claims := Sequence.Certificates.checked receipt
  exact ⟨necessary claims,covers claims,viaObligations claims⟩

theorem complete (k : Nat) :
    k < 6 ↔ ∃ r, published k = some r ∧ Sequence.Received r.core (series k) ∧
      Issued k r.identities r.files ∧ Sequence.Covers (atIndex k) ∧
      Sequence.Entire (atIndex k) := by
  constructor
  · intro small
    obtain ⟨r,identified,bound⟩ := allIndices small
    exact ⟨r,identified,bound.received,bound.replayed,(everyReceipt (r := r) bound.replayed).2⟩
  · rintro ⟨r,_,_,receipt,_⟩
    exact (everyReceipt (r := r) receipt).1

theorem past : ¬ Claims.Obligations 6 := fun h => (Nat.lt_irrefl 6) (necessary h)

end Makoto.S1.Loans.Nested.Borrow.Lengths.Use
