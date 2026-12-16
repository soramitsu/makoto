-- Check prefix preservation, insertion and folds through unchanged buckets.
namespace NativeProof.CollectionPushLemmas
open Makoto.Seq

-- The fold on the shorter prefix agrees, and both steps insert the same entry.

theorem foldSourceLength : @collections::fold_before_push#d.spec_wf.1@ := by
  intros
  omega

theorem foldPushedLength : @collections::fold_before_push#d.spec_wf.2@ := by
  intros
  omega

theorem foldPushAgain : @collections::fold_before_push#s3.precondition.1@ := by
  intros
  assumption

theorem foldPreviousLength : @collections::fold_before_push#s3.precondition.2@ := by
  intros
  omega

theorem foldDecrease : @collections::fold_before_push#s3.termination.1@ := by
  intros
  omega

theorem foldPrefixIndex : @collections::fold_before_push#s4.precondition.1@ := by
  intros
  omega

theorem foldPushedTail : @collections::fold_before_push#s5.spec_wf.1@ := by
  intros
  omega

theorem foldSourceTail : @collections::fold_before_push#s5.spec_wf.2@ := by
  intros
  omega

theorem foldSameTail : @collections::fold_before_push#s5.assert.1@ := by
  iterate 9 intro
  intro pushed _ _ _ tail
  rw [pushed, tail]

theorem foldSourceStep : @collections::fold_before_push#s6.precondition.1@ := by
  intros
  omega

theorem foldPushedStep : @collections::fold_before_push#s7.precondition.1@ := by
  intros
  omega

theorem foldBeforePush : @collections::fold_before_push#d.lemma.1@ := by
  iterate 11 intro
  intro branch oldZero newZero ih _ tail oldStep newStep
  rcases branch with zero | more
  · rw [zero, oldZero zero, newZero zero]
  · have old := oldStep more
    have new := newStep more
    rw [Int.sub_add_cancel] at old new
    rw [old, new, ih more, tail more]

run_cmd do
  checkNativeProofAxioms ``foldSourceLength
  checkNativeProofAxioms ``foldPushedLength
  checkNativeProofAxioms ``foldPushAgain
  checkNativeProofAxioms ``foldPreviousLength
  checkNativeProofAxioms ``foldDecrease
  checkNativeProofAxioms ``foldPrefixIndex
  checkNativeProofAxioms ``foldPushedTail
  checkNativeProofAxioms ``foldSourceTail
  checkNativeProofAxioms ``foldSameTail
  checkNativeProofAxioms ``foldSourceStep
  checkNativeProofAxioms ``foldPushedStep
  checkNativeProofAxioms ``foldBeforePush

-- Validity also needs absence of the last key from the shorter prefix.

theorem validSourceLength : @collections::valid_before_push#d.spec_wf.1@ := by
  intros
  omega

theorem validPushedLength : @collections::valid_before_push#d.spec_wf.2@ := by
  intros
  omega

theorem validSourceStep : @collections::valid_before_push#s2.precondition.1@ := by
  intros
  omega

theorem validPushedStep : @collections::valid_before_push#s3.precondition.1@ := by
  intros
  omega

theorem validPrefixIndex : @collections::valid_before_push#s4.precondition.1@ := by
  intros
  omega

theorem validPushedTail : @collections::valid_before_push#s5.spec_wf.1@ := by
  intros
  omega

theorem validSourceTail : @collections::valid_before_push#s5.spec_wf.2@ := by
  intros
  omega

theorem validSameTail : @collections::valid_before_push#s5.assert.1@ := by
  iterate 8 intro
  intro pushed
  iterate 5 intro
  intro tail
  rw [pushed, tail]

theorem validPushAgain : @collections::valid_before_push#s6.precondition.1@ := by
  intros
  assumption

theorem validPreviousLength : @collections::valid_before_push#s6.precondition.2@ := by
  intros
  omega

theorem validShorter : @collections::valid_before_push#s6.precondition.3@ := by
  iterate 10 intro
  intro valid _ step
  intros
  exact (step.mp valid).2

theorem validDecrease : @collections::valid_before_push#s6.termination.1@ := by
  intros
  omega

theorem validForFoldPush : @collections::valid_before_push#s7.precondition.1@ := by
  intros
  assumption

theorem validForFoldLength : @collections::valid_before_push#s7.precondition.2@ := by
  intros
  omega

theorem validBeforePush : @collections::valid_before_push#d.lemma.1@ := by
  iterate 10 intro
  intro valid branch base oldStep newStep _ tail ih fold
  rcases branch with zero | more
  · rw [zero]
    exact base zero
  · apply (newStep more).mpr
    rw [tail more, ← fold more]
    exact ⟨((oldStep more).mp valid).1, ih more⟩

run_cmd do
  checkNativeProofAxioms ``validSourceLength
  checkNativeProofAxioms ``validPushedLength
  checkNativeProofAxioms ``validSourceStep
  checkNativeProofAxioms ``validPushedStep
  checkNativeProofAxioms ``validPrefixIndex
  checkNativeProofAxioms ``validPushedTail
  checkNativeProofAxioms ``validSourceTail
  checkNativeProofAxioms ``validSameTail
  checkNativeProofAxioms ``validPushAgain
  checkNativeProofAxioms ``validPreviousLength
  checkNativeProofAxioms ``validShorter
  checkNativeProofAxioms ``validDecrease
  checkNativeProofAxioms ``validForFoldPush
  checkNativeProofAxioms ``validForFoldLength
  checkNativeProofAxioms ``validBeforePush

-- The new tail belongs to the bucket and its key is fresh.

theorem oldValidLength : @collections::pushed_chain#d.spec_wf.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem pushedHashLength : @collections::pushed_chain#d.spec_wf.2@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem oldEmptyLength : @collections::pushed_chain#d.spec_wf.3@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem newValidLength : @collections::pushed_chain#d.spec_wf.4@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem newMapLength : @collections::pushed_chain#d.spec_wf.5@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem oldMapLength : @collections::pushed_chain#d.spec_wf.6@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem pushedLength : @collections::pushed_chain#s1.assert.1@ := by
  iterate 9 intro
  intro pushed
  intros
  rw [pushed, len_push]

theorem pushedLastIndex : @collections::pushed_chain#s2.spec_wf.1@ := by
  iterate 15 intro
  intro length
  intros
  exact ⟨len_nonneg _, by rw [length]; omega⟩

theorem pushedLast : @collections::pushed_chain#s2.assert.1@ := by
  iterate 9 intro
  intro pushed
  intros
  rw [pushed, get_push_last]

theorem pushForValid : @collections::pushed_chain#s3.precondition.1@ := by
  intros
  assumption

theorem pushForValidBounds : @collections::pushed_chain#s3.precondition.2@ := by
  iterate 15 intro
  intro length
  intros
  exact ⟨⟨len_nonneg _, Int.le_refl _⟩, by rw [length]; omega⟩

theorem oldValid : @collections::pushed_chain#s3.precondition.3@ := by
  intros
  assumption

theorem pushForEmpty : @collections::pushed_chain#s4.precondition.1@ := by
  intros
  assumption

theorem pushForEmptyBounds : @collections::pushed_chain#s4.precondition.2@ := by
  iterate 15 intro
  intro length
  intros
  exact ⟨⟨len_nonneg _, Int.le_refl _⟩, by rw [length]; omega⟩

theorem pushForMap : @collections::pushed_chain#s5.precondition.1@ := by
  intros
  assumption

theorem pushForMapBounds : @collections::pushed_chain#s5.precondition.2@ := by
  iterate 15 intro
  intro length
  intros
  exact ⟨⟨len_nonneg _, Int.le_refl _⟩, by rw [length]; omega⟩

theorem pushedNonempty : @collections::pushed_chain#s6.precondition.1@ := by
  intro a
  iterate 14 intro
  intro length
  intros
  have := len_nonneg a.elems
  exact ⟨by omega, Int.le_refl _⟩

theorem pushedFoldIndex : @collections::pushed_chain#s7.precondition.1@ := by
  iterate 15 intro
  intro length
  intros
  exact ⟨len_nonneg _, by rw [length]; omega⟩

theorem pushedValid : @collections::pushed_chain#d.lemma.1@ := by
  iterate 11 intro
  intro placed fresh _ _ length last valid emptyFold _ step _
  apply step.mpr
  rw [length, Int.add_sub_cancel, last, ← emptyFold]
  exact ⟨⟨placed, fresh⟩, valid⟩

theorem pushedFold : @collections::pushed_chain#d.lemma.2@ := by
  iterate 15 intro
  intro length last _ _ fold _ step
  rw [length, step, last, ← fold]

run_cmd do
  checkNativeProofAxioms ``oldValidLength
  checkNativeProofAxioms ``pushedHashLength
  checkNativeProofAxioms ``oldEmptyLength
  checkNativeProofAxioms ``newValidLength
  checkNativeProofAxioms ``newMapLength
  checkNativeProofAxioms ``oldMapLength
  checkNativeProofAxioms ``pushedLength
  checkNativeProofAxioms ``pushedLastIndex
  checkNativeProofAxioms ``pushedLast
  checkNativeProofAxioms ``pushForValid
  checkNativeProofAxioms ``pushForValidBounds
  checkNativeProofAxioms ``oldValid
  checkNativeProofAxioms ``pushForEmpty
  checkNativeProofAxioms ``pushForEmptyBounds
  checkNativeProofAxioms ``pushForMap
  checkNativeProofAxioms ``pushForMapBounds
  checkNativeProofAxioms ``pushedNonempty
  checkNativeProofAxioms ``pushedFoldIndex
  checkNativeProofAxioms ``pushedValid
  checkNativeProofAxioms ``pushedFold

-- A key from another bucket commutes with each step of the fold.

theorem otherValidLength : @collections::fold_other_insert#d.spec_wf.1@ := by
  intros
  assumption

theorem otherKeyLength : @collections::fold_other_insert#d.spec_wf.2@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem otherInsertedLength : @collections::fold_other_insert#d.spec_wf.3@ := by
  intros
  assumption

theorem otherBaseLength : @collections::fold_other_insert#d.spec_wf.4@ := by
  intros
  assumption

theorem otherValidIndex : @collections::fold_other_insert#s3.precondition.1@ := by
  intros
  omega

theorem otherValidStep : @collections::fold_other_insert#s3.precondition.2@ := by
  intros
  rw [Int.sub_add_cancel]
  assumption

theorem otherLastIndex : @collections::fold_other_insert#s4.spec_wf.1@ := by
  intros
  omega

theorem otherHash : @collections::fold_other_insert#s4.precondition.1@ := by
  iterate 12 intro
  intro other _ _ placed _
  rw [placed]
  exact other

theorem otherShorterLength : @collections::fold_other_insert#s5.precondition.1@ := by
  intros
  omega

theorem otherShorterValid : @collections::fold_other_insert#s5.precondition.2@ := by
  intros
  assumption

theorem otherShorterHash : @collections::fold_other_insert#s5.precondition.3@ := by
  intros
  assumption

theorem otherDecrease : @collections::fold_other_insert#s5.termination.1@ := by
  intros
  omega

theorem otherBaseIndex : @collections::fold_other_insert#s6.precondition.1@ := by
  intros
  omega

theorem otherInsertedIndex : @collections::fold_other_insert#s7.precondition.1@ := by
  intros
  omega

theorem commuteLength : @collections::fold_other_insert#s8.spec_wf.1@ := by
  intros
  omega

theorem commuteKeyIndex : @collections::fold_other_insert#s8.spec_wf.2@ := by
  intros
  omega

theorem commuteValueIndex : @collections::fold_other_insert#s8.spec_wf.3@ := by
  intros
  omega

theorem otherKeys : @collections::fold_other_insert#s8.precondition.1@ := by
  intros
  assumption

theorem foldOtherInsert : @collections::fold_other_insert#d.lemma.1@ := by
  iterate 13 intro
  intro branch baseZero insertedZero _ _ _ _ ih baseStep insertedStep commute
  rcases branch with zero | more
  · rw [zero, insertedZero zero, baseZero zero]
  · have base := baseStep more
    have inserted := insertedStep more
    rw [Int.sub_add_cancel] at base inserted
    rw [inserted, base, ih more, commute more]

run_cmd do
  checkNativeProofAxioms ``otherValidLength
  checkNativeProofAxioms ``otherKeyLength
  checkNativeProofAxioms ``otherInsertedLength
  checkNativeProofAxioms ``otherBaseLength
  checkNativeProofAxioms ``otherValidIndex
  checkNativeProofAxioms ``otherValidStep
  checkNativeProofAxioms ``otherLastIndex
  checkNativeProofAxioms ``otherHash
  checkNativeProofAxioms ``otherShorterLength
  checkNativeProofAxioms ``otherShorterValid
  checkNativeProofAxioms ``otherShorterHash
  checkNativeProofAxioms ``otherDecrease
  checkNativeProofAxioms ``otherBaseIndex
  checkNativeProofAxioms ``otherInsertedIndex
  checkNativeProofAxioms ``commuteLength
  checkNativeProofAxioms ``commuteKeyIndex
  checkNativeProofAxioms ``commuteValueIndex
  checkNativeProofAxioms ``otherKeys
  checkNativeProofAxioms ``foldOtherInsert

-- Updating a different cell preserves the entries read here.

theorem cellWriteIndex : @collections::untouched_cell#d.spec_wf.1@ := by
  intros
  assumption

theorem cellAfterIndex : @collections::untouched_cell#d.spec_wf.2@ := by
  intros
  rw [len_update]
  assumption

theorem cellBeforeIndex : @collections::untouched_cell#d.spec_wf.3@ := by
  intros
  assumption

theorem cellWrite : @collections::untouched_cell#s1.precondition.1@ := by
  intros
  assumption

theorem cellRead : @collections::untouched_cell#s1.precondition.2@ := by
  intros
  assumption

theorem cellDifferent : @collections::untouched_cell#s1.precondition.3@ := by
  intros
  assumption

theorem untouchedCell : @collections::untouched_cell#d.lemma.1@ := by
  iterate 10 intro
  intro different
  rw [get_update_miss _ _ different]

run_cmd do
  checkNativeProofAxioms ``cellWriteIndex
  checkNativeProofAxioms ``cellAfterIndex
  checkNativeProofAxioms ``cellBeforeIndex
  checkNativeProofAxioms ``cellWrite
  checkNativeProofAxioms ``cellRead
  checkNativeProofAxioms ``cellDifferent
  checkNativeProofAxioms ``untouchedCell

-- Equal contents suffice even when capacities differ.

theorem untouchedOldValidLength : @collections::untouched_chain#d.spec_wf.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem untouchedNewValidLength : @collections::untouched_chain#d.spec_wf.2@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem untouchedNewFoldLength : @collections::untouched_chain#d.spec_wf.3@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem untouchedOldFoldLength : @collections::untouched_chain#d.spec_wf.4@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem sameForValid : @collections::untouched_chain#s0.precondition.1@ := by
  iterate 7 intro
  intro same
  intros
  exact same.symm

theorem sameForValidBounds : @collections::untouched_chain#s0.precondition.2@ := by
  iterate 7 intro
  intro same
  intros
  rw [same]
  exact ⟨⟨len_nonneg _, Int.le_refl _⟩, Int.le_refl _⟩

theorem untouchedValidSource : @collections::untouched_chain#s0.precondition.3@ := by
  intros
  assumption

theorem sameForFold : @collections::untouched_chain#s1.precondition.1@ := by
  iterate 7 intro
  intro same
  intros
  exact same.symm

theorem sameForFoldBounds : @collections::untouched_chain#s1.precondition.2@ := by
  iterate 7 intro
  intro same
  intros
  rw [same]
  exact ⟨⟨len_nonneg _, Int.le_refl _⟩, Int.le_refl _⟩

theorem untouchedValid : @collections::untouched_chain#d.lemma.1@ := by
  iterate 7 intro
  intro same _ valid _
  rw [same]
  exact valid

theorem untouchedFold : @collections::untouched_chain#d.lemma.2@ := by
  iterate 7 intro
  intro same _ _ fold
  rw [same, fold]

run_cmd do
  checkNativeProofAxioms ``untouchedOldValidLength
  checkNativeProofAxioms ``untouchedNewValidLength
  checkNativeProofAxioms ``untouchedNewFoldLength
  checkNativeProofAxioms ``untouchedOldFoldLength
  checkNativeProofAxioms ``sameForValid
  checkNativeProofAxioms ``sameForValidBounds
  checkNativeProofAxioms ``untouchedValidSource
  checkNativeProofAxioms ``sameForFold
  checkNativeProofAxioms ``sameForFoldBounds
  checkNativeProofAxioms ``untouchedValid
  checkNativeProofAxioms ``untouchedFold

-- The later bucket keeps its entries and folds over the earlier insertion.

theorem laterOldValidLength : @collections::later_chain#d.spec_wf.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem laterKeyLength : @collections::later_chain#d.spec_wf.2@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem laterNewValidLength : @collections::later_chain#d.spec_wf.3@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem laterNewFoldLength : @collections::later_chain#d.spec_wf.4@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem laterOldFoldLength : @collections::later_chain#d.spec_wf.5@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem laterContents : @collections::later_chain#s0.precondition.1@ := by
  intros
  assumption

theorem laterValidSource : @collections::later_chain#s0.precondition.2@ := by
  intros
  assumption

theorem laterFoldLength : @collections::later_chain#s1.precondition.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem laterFoldValid : @collections::later_chain#s1.precondition.2@ := by
  intros
  assumption

theorem laterFoldHash : @collections::later_chain#s1.precondition.3@ := by
  intros
  assumption

theorem laterValid : @collections::later_chain#d.lemma.1@ := by
  intros
  assumption

theorem laterFold : @collections::later_chain#d.lemma.2@ := by
  iterate 15 intro
  intro same commute
  exact same.trans commute

run_cmd do
  checkNativeProofAxioms ``laterOldValidLength
  checkNativeProofAxioms ``laterKeyLength
  checkNativeProofAxioms ``laterNewValidLength
  checkNativeProofAxioms ``laterNewFoldLength
  checkNativeProofAxioms ``laterOldFoldLength
  checkNativeProofAxioms ``laterContents
  checkNativeProofAxioms ``laterValidSource
  checkNativeProofAxioms ``laterFoldLength
  checkNativeProofAxioms ``laterFoldValid
  checkNativeProofAxioms ``laterFoldHash
  checkNativeProofAxioms ``laterValid
  checkNativeProofAxioms ``laterFold

end NativeProof.CollectionPushLemmas
