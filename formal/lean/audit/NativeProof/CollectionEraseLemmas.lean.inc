namespace NativeProof.CollectionEraseLemmas
open Makoto.Seq Makoto.V2

-- A write preserving the selected bucket’s entries preserves every projection.

theorem cellOldIndex : @collections::equal_cell#d.spec_wf.1@ := by
  intros
  assumption

theorem cellWriteIndex : @collections::equal_cell#d.spec_wf.2@ := by
  intros
  assumption

theorem cellReadIndex : @collections::equal_cell#d.spec_wf.3@ := by
  intros
  rw [len_update]
  assumption

theorem cellSourceIndex : @collections::equal_cell#d.spec_wf.4@ := by
  intros
  assumption

theorem hitWriteIndex : @collections::equal_cell#s1.precondition.1@ := by
  intros
  assumption

theorem missWriteIndex : @collections::equal_cell#s2.precondition.1@ := by
  intros
  assumption

theorem missReadIndex : @collections::equal_cell#s2.precondition.2@ := by
  intros
  assumption

theorem missDistinct : @collections::equal_cell#s2.precondition.3@ := by
  intros
  assumption

theorem equalCell : @collections::equal_cell#d.lemma.1@ := by
  intro xs i j v _ _ bounds _ contents splitIndex _ _
  rcases splitIndex with same | other
  · subst j
    rw [get_update_hit _ _ bounds.1 bounds.2, contents]
  · rw [get_update_miss _ _ other]

run_cmd do
  checkNativeProofAxioms ``cellOldIndex
  checkNativeProofAxioms ``cellWriteIndex
  checkNativeProofAxioms ``cellReadIndex
  checkNativeProofAxioms ``cellSourceIndex
  checkNativeProofAxioms ``hitWriteIndex
  checkNativeProofAxioms ``missWriteIndex
  checkNativeProofAxioms ``missReadIndex
  checkNativeProofAxioms ``missDistinct
  checkNativeProofAxioms ``equalCell

-- Removing i joins a prefix of length i to a suffix of length len xs − (i + 1).

theorem lengthPrefix : @collections::erase_length#d.spec_wf.1@ := by
  intros
  omega

theorem lengthSuffix : @collections::erase_length#d.spec_wf.2@ := by
  intros
  omega

theorem lengthPrefixCall : @collections::erase_length#s0.precondition.1@ := by
  intros
  omega

theorem lengthSuffixCall : @collections::erase_length#s1.precondition.1@ := by
  intros
  omega

theorem lengthConcatLeft : @collections::erase_length#s2.spec_wf.1@ := by
  intros
  omega

theorem lengthConcatRight : @collections::erase_length#s2.spec_wf.2@ := by
  intros
  omega

theorem eraseLength : @collections::erase_length#d.lemma.1@ := by
  intro xs i _ index _ _ _
  rw [len_concat, len_subrange xs (by decide) index.1 (Int.le_of_lt index.2),
    len_subrange xs (by omega) index.2 (Int.le_refl _)]
  omega

run_cmd do
  checkNativeProofAxioms ``lengthPrefix
  checkNativeProofAxioms ``lengthSuffix
  checkNativeProofAxioms ``lengthPrefixCall
  checkNativeProofAxioms ``lengthSuffixCall
  checkNativeProofAxioms ``lengthConcatLeft
  checkNativeProofAxioms ``lengthConcatRight
  checkNativeProofAxioms ``eraseLength

-- Positions before i still select the same element from the prefix.

theorem beforePrefix : @collections::erase_before#d.spec_wf.1@ := by
  intros
  omega

theorem beforeSuffix : @collections::erase_before#d.spec_wf.2@ := by
  intros
  omega

theorem beforeReadPrefix : @collections::erase_before#d.spec_wf.3@ := by
  intros
  omega

theorem beforeReadSuffix : @collections::erase_before#d.spec_wf.4@ := by
  intros
  omega

theorem beforeReadIndex : @collections::erase_before#d.spec_wf.5@ := by
  intros
  omega

theorem beforeSourceIndex : @collections::erase_before#d.spec_wf.6@ := by
  intros
  omega

theorem beforeLengthCall : @collections::erase_before#s0.precondition.1@ := by
  intros
  omega

theorem beforeSliceBounds : @collections::erase_before#s1.precondition.1@ := by
  intros
  omega

theorem beforeSliceIndex : @collections::erase_before#s1.precondition.2@ := by
  intros
  omega

theorem beforeConcatLeft : @collections::erase_before#s2.spec_wf.1@ := by
  intros
  omega

theorem beforeConcatRight : @collections::erase_before#s2.spec_wf.2@ := by
  intros
  omega

theorem beforeLeftIndex : @collections::erase_before#s2.precondition.1@ := by
  intros
  omega

theorem beforeJoinedIndex : @collections::erase_before#s2.precondition.2@ := by
  intros
  omega

theorem eraseBefore : @collections::erase_before#d.lemma.1@ := by
  intro xs i j _ bounds _ _ _ _
  rw [get_concat_left _ _ (by rw [len_subrange xs (by decide) (by omega) (by omega)]; omega)]
  rw [get_subrange xs (by decide) (by omega) (by omega), Int.zero_add]

run_cmd do
  checkNativeProofAxioms ``beforePrefix
  checkNativeProofAxioms ``beforeSuffix
  checkNativeProofAxioms ``beforeReadPrefix
  checkNativeProofAxioms ``beforeReadSuffix
  checkNativeProofAxioms ``beforeReadIndex
  checkNativeProofAxioms ``beforeSourceIndex
  checkNativeProofAxioms ``beforeLengthCall
  checkNativeProofAxioms ``beforeSliceBounds
  checkNativeProofAxioms ``beforeSliceIndex
  checkNativeProofAxioms ``beforeConcatLeft
  checkNativeProofAxioms ``beforeConcatRight
  checkNativeProofAxioms ``beforeLeftIndex
  checkNativeProofAxioms ``beforeJoinedIndex
  checkNativeProofAxioms ``eraseBefore

-- Positions after i move left by one. The suffix starts at i + 1 in the source.

theorem afterPrefix : @collections::erase_after#d.spec_wf.1@ := by
  intros
  omega

theorem afterSuffix : @collections::erase_after#d.spec_wf.2@ := by
  intros
  omega

theorem afterReadPrefix : @collections::erase_after#d.spec_wf.3@ := by
  intros
  omega

theorem afterReadSuffix : @collections::erase_after#d.spec_wf.4@ := by
  intros
  omega

theorem afterReadIndex : @collections::erase_after#d.spec_wf.5@ := by
  intros
  omega

theorem afterSourceIndex : @collections::erase_after#d.spec_wf.6@ := by
  intros
  omega

theorem afterPrefixCall : @collections::erase_after#s0.precondition.1@ := by
  intros
  omega

theorem afterSuffixCall : @collections::erase_after#s1.precondition.1@ := by
  intros
  omega

theorem afterSliceBounds : @collections::erase_after#s2.precondition.1@ := by
  intros
  omega

theorem afterSliceIndex : @collections::erase_after#s2.precondition.2@ := by
  intros
  omega

theorem afterConcatLeft : @collections::erase_after#s3.spec_wf.1@ := by
  intros
  omega

theorem afterConcatRight : @collections::erase_after#s3.spec_wf.2@ := by
  intros
  omega

theorem afterRightIndex : @collections::erase_after#s3.precondition.1@ := by
  intros
  omega

theorem afterJoinedIndex : @collections::erase_after#s3.precondition.2@ := by
  intros
  omega

theorem eraseAfter : @collections::erase_after#d.lemma.1@ := by
  intro xs i j _ bounds _ _ _ _ _
  have left := len_subrange xs (show (0 : Int) ≤ 0 by decide) bounds.1.1
    (show i ≤ len xs by omega)
  rw [get_concat_right _ _ (by omega), left]
  rw [get_subrange xs (by omega) (by omega) (by omega),
    show i + 1 + (j - 1 - (i - 0)) = j by omega]

run_cmd do
  checkNativeProofAxioms ``afterPrefix
  checkNativeProofAxioms ``afterSuffix
  checkNativeProofAxioms ``afterReadPrefix
  checkNativeProofAxioms ``afterReadSuffix
  checkNativeProofAxioms ``afterReadIndex
  checkNativeProofAxioms ``afterSourceIndex
  checkNativeProofAxioms ``afterPrefixCall
  checkNativeProofAxioms ``afterSuffixCall
  checkNativeProofAxioms ``afterSliceBounds
  checkNativeProofAxioms ``afterSliceIndex
  checkNativeProofAxioms ``afterConcatLeft
  checkNativeProofAxioms ``afterConcatRight
  checkNativeProofAxioms ``afterRightIndex
  checkNativeProofAxioms ``afterJoinedIndex
  checkNativeProofAxioms ``eraseAfter

-- An absent key remains absent when a different key is removed.

theorem eraseAbsent : @collections::erase_absent#d.lemma.1@ := by
  intro m k q _ _ _ different absent
  simpa [Set.contains, Map.dom, Map.contains, Map.remove, Ne.symm different] using absent

run_cmd do
  checkNativeProofAxioms ``eraseAbsent

-- Deletion commutes with the fold over a chain assigned to another bucket.

theorem foldDomain : @collections::fold_remove_other#d.spec_wf.1@ := by
  intros
  assumption

theorem foldKeyLength : @collections::fold_remove_other#d.spec_wf.2@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem foldOriginalDomain : @collections::fold_remove_other#d.spec_wf.3@ := by
  intros
  assumption

theorem foldRemovedDomain : @collections::fold_remove_other#d.spec_wf.4@ := by
  intros
  assumption

theorem foldLastIndex : @collections::fold_remove_other#s3.precondition.1@ := by
  intros
  omega

theorem foldLastValid : @collections::fold_remove_other#s3.precondition.2@ := by
  intros
  rw [Int.sub_add_cancel]
  assumption

theorem foldKeyIndex : @collections::fold_remove_other#s4.spec_wf.1@ := by
  intros
  omega

theorem foldOtherHash : @collections::fold_remove_other#s4.precondition.1@ := by
  iterate 10 intro
  intro other _ _ hash _
  rw [hash]
  exact Ne.symm other

theorem foldRecursiveDomain : @collections::fold_remove_other#s5.precondition.1@ := by
  intros
  omega

theorem foldRecursiveValid : @collections::fold_remove_other#s5.precondition.2@ := by
  intros
  assumption

theorem foldRecursiveBucket : @collections::fold_remove_other#s5.precondition.3@ := by
  intros
  assumption

theorem foldDecrease : @collections::fold_remove_other#s5.termination.1@ := by
  intros
  omega

theorem foldOriginalIndex : @collections::fold_remove_other#s6.precondition.1@ := by
  intros
  omega

theorem foldRemovedIndex : @collections::fold_remove_other#s7.precondition.1@ := by
  intros
  omega

theorem foldPrefixDomain : @collections::fold_remove_other#s8.spec_wf.1@ := by
  intros
  omega

theorem foldCommutingKey : @collections::fold_remove_other#s8.spec_wf.2@ := by
  intros
  omega

theorem foldCommutingValue : @collections::fold_remove_other#s8.spec_wf.3@ := by
  intros
  omega

theorem foldOtherKey : @collections::fold_remove_other#s8.precondition.1@ := by
  intros
  assumption

theorem foldRemoveOther : @collections::fold_remove_other#d.lemma.1@ := by
  intro a n b q m _ _ _ _ _ _ branches empty emptyRemoved
  intro _ _ _ _ prior step removed commute
  rcases branches with zero | positive
  · rw [zero, empty zero, emptyRemoved zero]
  · have before := step positive
    have after := removed positive
    rw [Int.sub_add_cancel] at before after
    rw [before, after, commute positive, prior positive]

run_cmd do
  checkNativeProofAxioms ``foldDomain
  checkNativeProofAxioms ``foldKeyLength
  checkNativeProofAxioms ``foldOriginalDomain
  checkNativeProofAxioms ``foldRemovedDomain
  checkNativeProofAxioms ``foldLastIndex
  checkNativeProofAxioms ``foldLastValid
  checkNativeProofAxioms ``foldKeyIndex
  checkNativeProofAxioms ``foldOtherHash
  checkNativeProofAxioms ``foldRecursiveDomain
  checkNativeProofAxioms ``foldRecursiveValid
  checkNativeProofAxioms ``foldRecursiveBucket
  checkNativeProofAxioms ``foldDecrease
  checkNativeProofAxioms ``foldOriginalIndex
  checkNativeProofAxioms ``foldRemovedIndex
  checkNativeProofAxioms ``foldPrefixDomain
  checkNativeProofAxioms ``foldCommutingKey
  checkNativeProofAxioms ``foldCommutingValue
  checkNativeProofAxioms ``foldOtherKey
  checkNativeProofAxioms ``foldRemoveOther

end NativeProof.CollectionEraseLemmas
