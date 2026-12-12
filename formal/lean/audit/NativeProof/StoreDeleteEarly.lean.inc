-- Instantiated once for each delete error exit before the first write.
-- The store still satisfies the input invariant. Err rules out success.
theorem deleteValid : @refinement.1@ := by
  intros
  assumption

theorem deleteView : @postcondition.1@ := by
  intros
  rename_i returned
  rw [returned]
  exact ⟨fun ok => False.elim (absurd (show (1 : Int) = 0 from ok) (by decide)),
    fun _ => ⟨fun _ => rfl, fun bad => bad rfl⟩⟩

theorem deleteOrigin : @postcondition.2@ := by
  intros
  rfl

theorem deleteHead : @postcondition.3@ := by
  intros
  rename_i returned ok
  rw [returned] at ok
  change (1 : Int) = 0 at ok
  contradiction

theorem deleteUndo : @postcondition.4@ := by
  intros
  rfl

run_cmd do
  checkNativeProofAxioms ``deleteValid
  checkNativeProofAxioms ``deleteView
  checkNativeProofAxioms ``deleteOrigin
  checkNativeProofAxioms ``deleteHead
  checkNativeProofAxioms ``deleteUndo
