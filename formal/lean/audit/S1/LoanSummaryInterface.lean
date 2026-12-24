import LoanSummaryFamily
import LoanSummaryControls

/-! Compatibility with the older execution interface. The independent
proof of the original program goals is complete before obtaining the
optional interpreter comparison supplied by Sequence.conclude. -/
namespace Makoto.S1.Loans.Nested.Borrow.Summary
open Sequence Sequence.Demo Sequence.Certificates.Link Lengths Lengths.Merged
set_option autoImplicit false

theorem entire {spec : Spec} {d : Env} (proof : Guarantee spec d) :
    Sequence.Entire d :=
  ⟨proof.goals,proof.correct,fun _ _ h _ => Sequence.conclude proof.goals h⟩

theorem received {k : Nat} (small : k < 6) : Sequence.Entire (atIndex k) := by
  obtain ⟨_,_,proof⟩ := (family k).mp small
  exact entire proof.guarantees

theorem combinedEntire : Sequence.Entire good :=
  entire combined.guarantees

theorem linked : Combined.Bound16 ∧
    Summary.Release .mixed 1 Combined.packedCore Merged.p Combined.identities Combined.files batch ∧
    Sequence.Entire good :=
  ⟨Combined.bound,combined,combinedEntire⟩

end Makoto.S1.Loans.Nested.Borrow.Summary
