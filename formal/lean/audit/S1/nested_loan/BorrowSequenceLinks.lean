import BorrowSequenceObserved

namespace Makoto.S1.Loans.Nested.Borrow.Sequence.Demo
open Windows

theorem seriesLink :
    (∃ p, CoreBytes.Projected Series.raw Schema.decode p) ∧
      ∀ p, CoreBytes.Projected Series.raw Schema.decode p →
        graph p = some (series 1) ∧ Entire good :=
  fromBytes Series.received (rank := rank) covered

theorem lateLink :
    (∃ p, CoreBytes.Projected Late.raw Schema.decode p) ∧
      ∀ p, CoreBytes.Projected Late.raw Schema.decode p →
        graph p = some (series 6) ∧ ¬ Covers ((series 6).env rank) ∧
        ¬ AllGoals (program ((series 6).env rank)) :=
  rejectBytes Late.received (rank := rank) noLateWrite

end Makoto.S1.Loans.Nested.Borrow.Sequence.Demo
