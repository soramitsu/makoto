import BorrowIndex
import BorrowIndexClaims
import BorrowSequenceLinks

/-! Connect all ordered Ukehi statements with the proof obligations and
the independent execution guarantee. The two observed programs anchor
the index family at the actual literals 1 and 6. -/
namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Demo
open Windows
set_option maxHeartbeats 3000000

theorem equivalent (k : Nat) :
    (Claims.Obligations k ↔ Accepts (atIndex k)) ∧
    (Claims.Obligations k ↔ AllGoals (program (atIndex k))) ∧
    (Claims.Obligations k ↔ Entire (atIndex k)) := by
  obtain ⟨test,goals,execution⟩ := exactAt k
  exact ⟨(Claims.bounds k).trans test.symm,(Claims.bounds k).trans goals.symm,
    (Claims.bounds k).trans execution.symm⟩

def Agreement (raw : CoreBytes.Bytes) (claims : Prop) (k : Nat) :=
  (∃ p, CoreBytes.Projected raw Schema.decode p) ∧
    ∀ p, CoreBytes.Projected raw Schema.decode p →
      graph p = some (series k) ∧
      (claims ↔ Accepts (atIndex k)) ∧
      (claims ↔ AllGoals (program (atIndex k))) ∧
      (claims ↔ Entire (atIndex k))

theorem agreement {raw : CoreBytes.Bytes} {claims : Prop} {k : Nat}
    (observed : Received raw (series k)) (eq : claims = Claims.Obligations k) :
    Agreement raw claims k := by
  obtain ⟨p,proj,ident⟩ := observed
  refine ⟨⟨p,proj⟩,?_⟩
  intro q seen
  cases proj.unique seen
  rw [eq]
  exact ⟨ident,equivalent k⟩

theorem seriesAgreement : Agreement Series.raw Claims.Series 1 ∧ Claims.Series := by
  refine ⟨agreement Series.received Claims.exactSeries,?_⟩
  rw [Claims.exactSeries]
  exact Claims.sufficient (by decide)

theorem lateAgreement : Agreement Late.raw Claims.Late 6 ∧ ¬ Claims.Late := by
  refine ⟨agreement Late.received Claims.exactLate,?_⟩
  rw [Claims.exactLate,Claims.bounds]
  decide

end Makoto.S1.Loans.Nested.Borrow.Sequence.Demo
