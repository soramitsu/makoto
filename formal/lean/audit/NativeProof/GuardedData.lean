/-! The branch and substitution steps used by guarded data preparation.
    The Rust recognizer still has to supply actual Boolean terms, genuine
    equations from the active arm and the checked constructor's observations. -/
namespace NativeProof.GuardedData

theorem split (context reduced goal left right : Prop) (b : Bool)
    (weaken : context → reduced)
    (onTrue : context → b = true → (left ↔ goal))
    (onFalse : context → b = false → (right ↔ goal))
    (checked : reduced → (b = true → left) ∧ (b = false → right)) :
    context → goal := by
  intro h
  obtain ⟨t, f⟩ := checked (weaken h)
  cases b
  · exact (onFalse h rfl).mp (f rfl)
  · exact (onTrue h rfl).mp (t rfl)

theorem substitute {α : Type} (claim : α → Prop) (x value : α)
    (context guard : Prop) (eqn : context → guard → x = value)
    (h : context) (g : guard) : claim value ↔ claim x := by
  rw [eqn h g]

theorem missingArm :
    ¬ (∀ (b : Bool) (x : Nat), (b = true → x = 0) → x = 0) := by
  intro bad
  have impossible := bad false 1 (by simp)
  contradiction

end NativeProof.GuardedData
