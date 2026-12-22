import BorrowObserved
import BorrowControls

/-! Specialise the general result and the falsification principle to
all five decoded programs. The hypotheses on the decoder can always
be met, by the corresponding received theorem. -/
namespace Makoto.S1.Loans.Nested.Borrow.Example
open Windows

def Verified (raw : CoreBytes.Bytes) :=
  (∃ p, CoreBytes.Projected raw Schema.decode p) ∧
    ∀ p, CoreBytes.Projected raw Schema.decode p →
      ∃ h, graph p = some h ∧ Entire (h.world id)

def Rejected (raw : CoreBytes.Bytes) :=
  (∃ p, CoreBytes.Projected raw Schema.decode p) ∧
    ∀ p, CoreBytes.Projected raw Schema.decode p →
      ∃ h, graph p = some h ∧ ¬ Covers (h.world id) ∧ ¬ AllGoals (strict (h.world id))

theorem verified {raw : CoreBytes.Bytes} {copy : Bool}
    (r : Received raw (model copy 2 2)) : Verified raw := by
  have all := fromBytes r (covered copy)
  obtain ⟨_,proj,_⟩ := r
  refine ⟨⟨_,proj⟩,?_⟩
  intro p seen
  obtain ⟨_,found,_,entire⟩ := all _ seen
  exact ⟨_,found,entire⟩

theorem rejected {raw : CoreBytes.Bytes} {g : Graph} (r : Received raw g)
    (bad : ¬ AllGoals (strict (g.world id))) : Rejected raw := by
  obtain ⟨p,proj,shape⟩ := r
  refine ⟨⟨_,proj⟩,?_⟩
  intro q seen
  cases proj.unique seen
  exact ⟨_,shape,fun h => bad (entire h).1,bad⟩

theorem baselineLink : Verified Baseline.raw := verified Baseline.received
theorem copyLink : Verified Copy.raw := verified Copy.received
theorem overlapLink : Rejected Overlap.raw := rejected Overlap.received noOverlap
theorem pastEndLink : Rejected PastEnd.raw := rejected PastEnd.received noPastEnd
theorem emptyLink : Rejected Empty.raw := rejected Empty.received noEmpty

end Makoto.S1.Loans.Nested.Borrow.Example
