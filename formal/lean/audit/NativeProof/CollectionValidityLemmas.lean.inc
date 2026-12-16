-- A fold can use the recursive equation only when its entries, base
-- map and prefix length satisfy the domain in the emitted definition.
namespace NativeProof.CollectionValidityLemmas
open Makoto.Seq MakotoPkg.m_collections

theorem includeZeroDomain : @collections::include_zero#d.spec_wf.1@ := by
  intros
  exact ⟨Int.le_refl _, len_nonneg _⟩

run_cmd do
  checkNativeProofAxioms ``includeZeroDomain

theorem includeZeroResult : @collections::include_zero#d.lemma.1@ := by
  intro entries m wf base
  rw [sf_include_entries, dif_pos ⟨⟨wf, base⟩, Int.le_refl _, len_nonneg _⟩, dif_pos rfl]

run_cmd do
  checkNativeProofAxioms ``includeZeroResult

theorem includeStepNext : @collections::include_step#d.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``includeStepNext

theorem includeStepPrevious : @collections::include_step#d.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``includeStepPrevious

theorem includeStepKey : @collections::include_step#d.spec_wf.3@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``includeStepKey

theorem includeStepValue : @collections::include_step#d.spec_wf.4@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``includeStepValue

theorem includeStepResult : @collections::include_step#d.lemma.1@ := by
  intro entries m i wf base bounds
  rw [sf_include_entries, dif_pos ⟨⟨wf, base⟩, by omega, by omega⟩,
    dif_neg (show i + 1 ≠ 0 by omega), Int.add_sub_cancel]

run_cmd do
  checkNativeProofAxioms ``includeStepResult

theorem validZeroDomain : @collections::valid_zero#d.spec_wf.1@ := by
  intros
  exact ⟨Int.le_refl _, len_nonneg _⟩

run_cmd do
  checkNativeProofAxioms ``validZeroDomain

theorem validZeroResult : @collections::valid_zero#d.lemma.1@ := by
  intro entries b wf
  rw [sf_chain_valid, dif_pos ⟨wf, Int.le_refl _, len_nonneg _⟩, dif_pos rfl]
  trivial

run_cmd do
  checkNativeProofAxioms ``validZeroResult

-- The emitted conjunctions in chain_valid short-circuit. Expose both
-- tests before projecting validity of the shorter prefix.
private theorem guarded (p q : Prop) [Decidable p] :
    (if _ : p then q else False) ↔ p ∧ q := by
  by_cases h : p <;> simp [h]

theorem validStepCurrent : @collections::valid_step#d.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validStepCurrent

theorem validStepKey : @collections::valid_step#d.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validStepKey

theorem validStepLength : @collections::valid_step#d.spec_wf.3@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validStepLength

theorem validStepHashDomain : @collections::valid_step#d.spec_wf.4@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``validStepHashDomain

theorem validStepFold : @collections::valid_step#d.spec_wf.5@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validStepFold

theorem validStepPriorKey : @collections::valid_step#d.spec_wf.6@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validStepPriorKey

theorem validStepPrevious : @collections::valid_step#d.spec_wf.7@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validStepPrevious

theorem validStepResult : @collections::valid_step#d.lemma.1@ := by
  intro a n k wf bounds
  rw [sf_chain_valid, dif_pos ⟨wf, by omega, bounds.2⟩, dif_neg (show n ≠ 0 by omega)]
  simp only [guarded]

run_cmd do
  checkNativeProofAxioms ``validStepResult

theorem validLastNext : @collections::valid_last#d.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validLastNext

theorem validLastPrevious : @collections::valid_last#d.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validLastPrevious

theorem validLastKey : @collections::valid_last#d.spec_wf.3@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``validLastKey

theorem validLastLength : @collections::valid_last#d.spec_wf.4@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``validLastLength

theorem validLastHashDomain : @collections::valid_last#d.spec_wf.5@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``validLastHashDomain

theorem validLastFold : @collections::valid_last#d.spec_wf.6@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validLastFold

theorem validLastPriorKey : @collections::valid_last#d.spec_wf.7@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``validLastPriorKey

theorem validLastPrefix : @collections::valid_last#d.lemma.1@ := by
  intro entries i b wf bounds ok
  have step := (validStepResult entries (i + 1) b wf ⟨by omega, by omega⟩).mp ok
  rw [Int.add_sub_cancel] at step
  exact step.2

run_cmd do
  checkNativeProofAxioms ``validLastPrefix

theorem validLastHash : @collections::valid_last#d.lemma.2@ := by
  intro entries i b wf bounds ok
  have step := (validStepResult entries (i + 1) b wf ⟨by omega, by omega⟩).mp ok
  rw [Int.add_sub_cancel] at step
  exact step.1.1

run_cmd do
  checkNativeProofAxioms ``validLastHash

theorem validLastFresh : @collections::valid_last#d.lemma.3@ := by
  intro entries i b wf bounds ok
  have step := (validStepResult entries (i + 1) b wf ⟨by omega, by omega⟩).mp ok
  rw [Int.add_sub_cancel] at step
  exact step.1.2

run_cmd do
  checkNativeProofAxioms ``validLastFresh

theorem distinctHashLeft : @collections::distinct_hash#d.spec_wf.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``distinctHashLeft

theorem distinctHashRight : @collections::distinct_hash#d.spec_wf.2@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``distinctHashRight

theorem distinctHashResult : @collections::distinct_hash#d.lemma.1@ := by
  intro x y _ _ different same
  subst y
  exact different rfl

run_cmd do
  checkNativeProofAxioms ``distinctHashResult

-- Each bucket is checked independently. The view threads the result of
-- each empty fold into the next one, in increasing bucket order.
theorem emptyBucketsLength0 : @collections::valid_empty_buckets#d.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``emptyBucketsLength0

theorem emptyBucketsLength1 : @collections::valid_empty_buckets#d.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``emptyBucketsLength1

theorem emptyBucketsLength2 : @collections::valid_empty_buckets#d.spec_wf.3@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``emptyBucketsLength2

theorem emptyBucketsLength3 : @collections::valid_empty_buckets#d.spec_wf.4@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``emptyBucketsLength3

theorem emptyBucketsValid0 : @collections::valid_empty_buckets#s0.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``emptyBucketsValid0

theorem emptyBucketsFold0 : @collections::valid_empty_buckets#s1.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``emptyBucketsFold0

theorem emptyBucketsValid1 : @collections::valid_empty_buckets#s2.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``emptyBucketsValid1

theorem emptyBucketsFold1 : @collections::valid_empty_buckets#s3.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``emptyBucketsFold1

theorem emptyBucketsValid2 : @collections::valid_empty_buckets#s4.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``emptyBucketsValid2

theorem emptyBucketsFold2 : @collections::valid_empty_buckets#s5.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``emptyBucketsFold2

theorem emptyBucketsValid3 : @collections::valid_empty_buckets#s6.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``emptyBucketsValid3

theorem emptyBucketsFold3 : @collections::valid_empty_buckets#s7.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``emptyBucketsFold3

theorem emptyBucketsValid : @collections::valid_empty_buckets#d.lemma.1@ := by
  intro t _ n0 n1 n2 n3 v0 _ v1 _ v2 _ v3 _
  rw [sf_valid, n0, n1, n2, n3]
  exact ⟨⟨⟨v0, v1⟩, v2⟩, v3⟩

run_cmd do
  checkNativeProofAxioms ``emptyBucketsValid

theorem emptyBucketsView : @collections::valid_empty_buckets#d.lemma.2@ := by
  intro t _ n0 n1 n2 n3 _ f0 _ f1 _ f2 _ f3
  unfold sf_0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577
  rw [n0, n1, n2, n3, f0, f1, f2, f3]

run_cmd do
  checkNativeProofAxioms ``emptyBucketsView

-- Equal entry sequences can have different capacities. Rewrite only
-- their elements and the recursive fold, preserving both vectors.
theorem foldEqualLeft : @collections::fold_equal#d.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foldEqualLeft

theorem foldEqualRight : @collections::fold_equal#d.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foldEqualRight

theorem foldEqualEntries : @collections::fold_equal#s1.precondition.1@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``foldEqualEntries

theorem foldEqualShorter : @collections::fold_equal#s1.precondition.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foldEqualShorter

theorem foldEqualDecrease : @collections::fold_equal#s1.termination.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foldEqualDecrease

theorem foldEqualLeftStep : @collections::fold_equal#s2.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foldEqualLeftStep

theorem foldEqualRightStep : @collections::fold_equal#s3.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foldEqualRightStep

theorem foldEqualResult : @collections::fold_equal#d.lemma.1@ := by
  intro a b m n _ _ _ same bounds casesN smaller stepA stepB zeroA zeroB
  rcases casesN with pos | stop
  · rw [Int.sub_add_cancel] at stepA stepB
    rw [stepA pos, stepB pos, smaller pos, same]
  · rw [show n = 0 by omega, zeroA stop, zeroB stop]

run_cmd do
  checkNativeProofAxioms ``foldEqualResult

theorem validEqualLeft : @collections::valid_equal#d.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validEqualLeft

theorem validEqualRight : @collections::valid_equal#d.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validEqualRight

theorem validEqualLeftStep : @collections::valid_equal#s1.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validEqualLeftStep

theorem validEqualRightStep : @collections::valid_equal#s2.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validEqualRightStep

theorem validEqualFoldEntries : @collections::valid_equal#s3.precondition.1@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``validEqualFoldEntries

theorem validEqualFoldBounds : @collections::valid_equal#s3.precondition.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validEqualFoldBounds

theorem validEqualEntries : @collections::valid_equal#s4.precondition.1@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``validEqualEntries

theorem validEqualShorter : @collections::valid_equal#s4.precondition.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validEqualShorter

theorem validEqualPrefix : @collections::valid_equal#s4.precondition.3@ := by
  intro a b n k _ _ _ _ ok _ step _ _
  exact (step.mp ok).2

run_cmd do
  checkNativeProofAxioms ``validEqualPrefix

theorem validEqualDecrease : @collections::valid_equal#s4.termination.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``validEqualDecrease

theorem validEqualResult : @collections::valid_equal#d.lemma.1@ := by
  intro a b n k _ _ same bounds ok casesN stepA stepB fold smaller zero
  rcases casesN with pos | stop
  · have last := ((stepA pos).mp ok).1
    rw [same, fold pos] at last
    exact (stepB pos).mpr ⟨last, smaller pos⟩
  · rw [show n = 0 by omega]
    exact zero stop

run_cmd do
  checkNativeProofAxioms ``validEqualResult

end NativeProof.CollectionValidityLemmas
