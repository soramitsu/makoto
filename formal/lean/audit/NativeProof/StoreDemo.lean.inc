namespace NativeProof.StoreDemo

-- Every call in main uses the same key, "colour".
private theorem colour : MakotoPkg.m_string.sf_utf8 [99, 111, 108, 111, 117, 114] :=
  NativeProof.StoreCaller.asciiUtf8 _ (by decide)

-- The successful length comparison permits reading the same index in
-- both slices. The loop advances its counter before reading that index.
theorem comparisonEntry : @main::same_bytes#s9.invariant_entry.1@ := by
  intros
  omega

theorem comparisonStep : @main::same_bytes#s9.invariant_preserved.1@ := by
  iterate 37 intro
  intro test reached
  intros
  have entered := of_decide_eq_true (test.symm.trans reached)
  omega

theorem comparisonDecreases : @main::same_bytes#s9.termination.1@ := by
  intros
  omega

theorem comparisonIncrement : @main::same_bytes#s12.overflow.1@ := by
  iterate 30 intro
  intro test reached
  intros
  have entered := of_decide_eq_true (test.symm.trans reached)
  omega

theorem actualIndex : @main::same_bytes#s14.bounds.1@ := by
  iterate 32 intro
  intro test reached
  intros
  have entered := of_decide_eq_true (test.symm.trans reached)
  omega

theorem expectedIndex : @main::same_bytes#s16.bounds.1@ := by
  iterate 22 intro
  intro unequal same
  iterate 10 intro
  intro test reached
  intros
  have lengths := Classical.byContradiction (of_decide_eq_false (unequal.symm.trans same))
  have entered := of_decide_eq_true (test.symm.trans reached)
  omega

run_cmd do
  checkNativeProofAxioms ``comparisonEntry
  checkNativeProofAxioms ``comparisonStep
  checkNativeProofAxioms ``comparisonDecreases
  checkNativeProofAxioms ``comparisonIncrement
  checkNativeProofAxioms ``actualIndex
  checkNativeProofAxioms ``expectedIndex

-- The first successful result tag guards the optional value. The
-- hit arm additionally requires Some. Missing keys use a second tag test.
theorem readValid : @main::show#s0.refinement.1@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``readValid

theorem readKey : @main::show#s0.precondition.1@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``readKey

theorem readResult : @main::show#s4.variant.1@ := by
  iterate 14 intro
  intro tag _ _ test reached
  rw [← tag]
  exact of_decide_eq_true (test.symm.trans reached)

run_cmd do
  checkNativeProofAxioms ``readResult

theorem hitResult : @main::show#s12.variant.1@ := by
  iterate 25 intro
  intro branch ok
  iterate 9 intro
  intro failed _ onError reached
  rcases branch with yes | no
  · exact ok yes
  · rw [onError no, failed no] at reached
    contradiction

run_cmd do
  checkNativeProofAxioms ``hitResult

theorem hitValue : @main::show#s13.variant.1@ := by
  iterate 25 intro
  intro branch _ tag _ _ test payload _ miss _ onNone failed onOk onError reached _
  rcases branch with yes | no
  · rcases payload yes with hit | absent
    · have present := of_decide_eq_true ((test yes).symm.trans hit)
      rw [tag yes] at present
      split at present
      · assumption
      · omega
    · rw [onOk yes, onNone yes absent, miss yes absent] at reached
      contradiction
  · rw [onError no, failed no] at reached
    contradiction

run_cmd do
  checkNativeProofAxioms ``hitValue

theorem missResult : @main::show#s24.variant.1@ := by
  iterate 42 intro
  intro tag _ _ test reached
  rw [← tag]
  exact of_decide_eq_true (test.symm.trans reached)

run_cmd do
  checkNativeProofAxioms ``missResult

-- Follow each table through the writes that precede the next call.
-- The intervening calls to show borrow the store without changing it.
theorem initialKey : @main::main#s2.precondition.1@ := by
  intros
  exact colour

run_cmd do
  checkNativeProofAxioms ``initialKey

theorem initialValid : @main::main#s2.refinement.1@ := by
  intro _ _ _ _ valid _ _ result store _
  rw [store, result]
  exact valid

run_cmd do
  checkNativeProofAxioms ``initialValid

theorem replaceKey : @main::main#s7.precondition.1@ := by
  intros
  exact colour

run_cmd do
  checkNativeProofAxioms ``replaceKey

theorem replaceValid : @main::main#s7.refinement.1@ := by
  iterate 16 intro
  intro valid _ _ _ _ _ _ store
  intros
  rw [store]
  exact valid

run_cmd do
  checkNativeProofAxioms ``replaceValid

theorem displayKey : @main::main#s12.precondition.1@ := by
  intros
  exact colour

run_cmd do
  checkNativeProofAxioms ``displayKey

theorem displayValid : @main::main#s12.refinement.1@ := by
  iterate 33 intro
  intro valid _ _ _ _ _ _ store
  intros
  rw [store]
  exact valid

run_cmd do
  checkNativeProofAxioms ``displayValid

theorem eraseKey : @main::main#s17.precondition.1@ := by
  intros
  exact colour

run_cmd do
  checkNativeProofAxioms ``eraseKey

theorem eraseValid : @main::main#s17.refinement.1@ := by
  iterate 36 intro
  intro valid _ _ _ _ _ _ store
  intros
  rw [store]
  exact valid

run_cmd do
  checkNativeProofAxioms ``eraseValid

theorem eraseResult : @main::main#s22.variant.1@ := by
  iterate 66 intro
  intro tag _ _ test reached
  rw [← tag]
  exact of_decide_eq_true (test.symm.trans reached)

run_cmd do
  checkNativeProofAxioms ``eraseResult

theorem missingKey : @main::main#s29.precondition.1@ := by
  intros
  exact colour

run_cmd do
  checkNativeProofAxioms ``missingKey

theorem missingValid : @main::main#s29.refinement.1@ := by
  iterate 62 intro
  intro valid _ _ _ _ store
  intros
  rw [store]
  exact valid

run_cmd do
  checkNativeProofAxioms ``missingValid

theorem rewindValid : @main::main#s34.refinement.1@ := by
  iterate 65 intro
  intro valid _ _ _ _ store
  intros
  rw [store]
  exact valid

run_cmd do
  checkNativeProofAxioms ``rewindValid

theorem rewindResult : @main::main#s39.variant.1@ := by
  iterate 105 intro
  intro tag _ _ test reached
  rw [← tag]
  exact of_decide_eq_true (test.symm.trans reached)

run_cmd do
  checkNativeProofAxioms ``rewindResult

theorem restoredKey : @main::main#s46.precondition.1@ := by
  intros
  exact colour

run_cmd do
  checkNativeProofAxioms ``restoredKey

theorem restoredValid : @main::main#s46.refinement.1@ := by
  iterate 100 intro
  intro valid _ _ _ _ _ store
  intros
  rw [store]
  exact valid

run_cmd do
  checkNativeProofAxioms ``restoredValid

end NativeProof.StoreDemo
