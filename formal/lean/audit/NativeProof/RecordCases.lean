import Makoto.Proof.Seq

/-! Local obligations of record-case preparation. The Rust traversal must
supply the actual equality, scope, declaration and covering cases. -/
namespace NativeProof.RecordCases

/-- The fresh integer may depend on this valuation. Distinct hypotheses
need distinct witnesses. -/
theorem specializeGuard (P : Int → Prop) (Q : Prop) :
    ((∀ i, P i) → Q) ↔ ∃ i, P i → Q := by
  constructor
  · intro h
    by_cases q : Q
    · exact ⟨0, fun _ => q⟩
    · obtain ⟨i, bad⟩ := Classical.not_forall.mp (fun all => q (h all))
      exact ⟨i, fun hi => (bad hi).elim⟩
  · rintro ⟨i, h⟩ all
    exact h (all i)

/-- Both the old equalities and the current guard are available while
rewriting. Discarding a fact afterwards only weakens the conjunction. -/
theorem rewriteFact {α : Type} (context : Prop) (F : α → Prop) (x y : α)
    (equation : context → x = y) (fact : context → F x) :
    context → F y := by
  intro h
  rw [← equation h]
  exact fact h

theorem refuteCases {α : Type} (context goal : Prop) (cases : α → Prop)
    (cover : context → ¬goal → ∃ x, cases x)
    (closed : ∀ x, context → ¬goal → cases x → False) :
    context → goal := by
  intro h
  apply Classical.byContradiction
  intro bad
  obtain ⟨x, hx⟩ := cover h bad
  exact closed x h bad hx

theorem binaryTag (n : Int) (lo : 0 ≤ n) (hi : n < 2) : n = 0 ∨ n = 1 := by omega

theorem lastIndex (i n : Int) (hi : i < n + 1) : i < n ∨ i = n := by omega

theorem rangeCases (i : Int) (width : Nat) (lo : 0 ≤ i) (hi : i < (width : Int)) :
    ∃ k ∈ List.range width, i = (k : Int) := by
  refine ⟨i.toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

open Makoto.Seq

/-- Every field observation, including the sequence view of a nested
vector, commutes with both in-range reductions of an append. -/
theorem observePush {α β : Type} [Inhabited α] (observe : α → β)
    (xs : List α) (x : α) :
    observe (get (push xs x) (len xs)) = observe x ∧
    ∀ i, 0 ≤ i → i < len xs →
      observe (get (push xs x) i) = observe (get xs i) := by
  constructor
  · rw [get_push_last]
  · intro i _ hi
    rw [get_push_prefix xs x hi]

end NativeProof.RecordCases
