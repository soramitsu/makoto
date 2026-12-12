-- Instantiated once for each put error exit before the first write.
-- The store still satisfies the input invariant. Err rules out success.
theorem putValid : @refinement.1@ := by
  intros
  assumption

theorem putUpdated : @postcondition.1@ := by
  intros
  rename_i err ok
  rw [err] at ok
  exact ((by decide : (1 : Int) ≠ 0) ok).elim

theorem putUnchanged : @postcondition.2@ := by
  intros
  rfl

theorem putNonempty : @postcondition.3@ := by
  intros
  rename_i err ok
  rw [err] at ok
  exact ((by decide : (1 : Int) ≠ 0) ok).elim

theorem putOrigin : @postcondition.4@ := by
  intros
  rfl

theorem putSaved : @postcondition.5@ := by
  intros
  rename_i err ok
  rw [err] at ok
  exact ((by decide : (1 : Int) ≠ 0) ok).elim

theorem putHistory : @postcondition.6@ := by
  intros
  rfl

run_cmd do
  checkNativeProofAxioms ``putValid
  checkNativeProofAxioms ``putUpdated
  checkNativeProofAxioms ``putUnchanged
  checkNativeProofAxioms ``putNonempty
  checkNativeProofAxioms ``putOrigin
  checkNativeProofAxioms ``putSaved
  checkNativeProofAxioms ``putHistory
