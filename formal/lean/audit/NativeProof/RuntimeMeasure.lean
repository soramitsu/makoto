import audit.NativeProof.RuntimeMeasureSource
import audit.NativeProof.Measure

namespace NativeProof.RuntimeMeasure

/-- Both implementations truncate to the shorter list. Their truth values agree
even for a negative endpoint, an empty tuple or mismatched input lengths. -/
def logical (old new : List Int) := Measure.claim (min old.length new.length) (new.getD · 0) (old.getD · 0)

private theorem cons (o n : Int) (os ns : List Int) :
    logical (o :: os) (n :: ns) ↔ (0 ≤ o ∧ n < o) ∨ (n = o ∧ logical os ns) := by
  simp only [logical, Measure.at_index, List.length_cons]
  constructor
  · rintro ⟨j, bound, same, nonneg, smaller⟩
    cases j with
    | zero => exact Or.inl ⟨nonneg, smaller⟩
    | succ j =>
      exact Or.inr ⟨same 0 (by omega), j, by omega, fun k h => same (k+1) (by omega), nonneg, smaller⟩
  · rintro (⟨nonneg, smaller⟩ | ⟨head, j, bound, same, nonneg, smaller⟩)
    · exact ⟨0, by omega, by simp, nonneg, smaller⟩
    · refine ⟨j+1, by omega, ?_, nonneg, smaller⟩
      intro k hk
      cases k with
      | zero => exact head
      | succ k => exact same k (by omega)

theorem walk_agrees (old new : List Int) : walk old new = true ↔ logical old new := by
  induction old generalizing new with
  | nil => cases new <;> simp [walk,logical,Measure.at_index]
  | cons o os ih =>
    cases new with
    | nil => simp [walk,logical,Measure.at_index]
    | cons n ns =>
      rw [cons]
      by_cases h : n = o
      · simp [walk,h,ih]
      · simp [walk,h,and_comm]

theorem interpreted (old new : List Int) :
    (loopCheck old new = true ↔ logical old new) ∧ (callCheck old new = true ↔ logical old new) :=
  ⟨walk_agrees _ _, walk_agrees _ _⟩

end NativeProof.RuntimeMeasure
