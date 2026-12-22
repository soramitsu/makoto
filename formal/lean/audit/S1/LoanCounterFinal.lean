import LoanRebaseBound
import LoanCounterExecution

/-! Close the two certificate groups against a single manifest.
The elaborator consumes the published statement strings directly.
The kernel must accept the proofs at the resulting types. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined
open NativeProof Windows
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

elab "publishedLoanCounterClaims" : term => parsePublished source

theorem all_statements : publishedLoanCounterClaims := published

theorem same_program : CoreBytes.Projected (Identity.pack dataCore) Schema.decode
    Joint.Combined.merged := by
  rw [packed]
  exact Joint.Combined.projected

def Certified :=
  Bound16 ∧ LastEight ∧ (actualInventory ∧ Makoto.S1.Bridge.LoanGoals.Literal.Published) ∧
  (∃ p, CoreBytes.Projected (Identity.pack dataCore) Schema.decode p) ∧
  ∀ p, CoreBytes.Projected (Identity.pack dataCore) Schema.decode p → Joint.Combined.Sound p

theorem verified : Certified := by
  refine ⟨bound,lastEight,all_statements,⟨_,same_program⟩,?_⟩
  intro p read
  cases same_program.unique read
  exact Joint.Combined.checked_program

#print axioms all_statements
#print axioms same_program
#print axioms verified
end Makoto.S1.Loans.Nested.Borrow.Sequence.Certificates.Link.Combined
