namespace NativeProof.CollectionPrefixLemmas
open Makoto.Seq Makoto.V2

-- Before the removed entry, the prefix has the same keys and the same fold.

theorem keepLeft : @collections::keep_prefix#d.spec_wf.1@ := by
  intros
  omega

theorem keepRight : @collections::keep_prefix#d.spec_wf.2@ := by
  intros
  omega

theorem keepOriginalDomain : @collections::keep_prefix#d.spec_wf.3@ := by
  intros
  omega

theorem keepResultDomain : @collections::keep_prefix#d.spec_wf.4@ := by
  intros
  omega

theorem keepResultFoldDomain : @collections::keep_prefix#d.spec_wf.5@ := by
  intros
  omega

theorem keepOriginalFoldDomain : @collections::keep_prefix#d.spec_wf.6@ := by
  intros
  omega

theorem keepLastIndex : @collections::keep_prefix#s4.precondition.1@ := by
  intros
  omega

theorem keepLastValid : @collections::keep_prefix#s4.precondition.2@ := by
  intros
  rw [Int.sub_add_cancel]
  assumption

theorem keepStepDomain : @collections::keep_prefix#s5.precondition.1@ := by
  intros
  omega

theorem keepBeforeIndex : @collections::keep_prefix#s6.precondition.1@ := by
  intros
  omega

theorem keepBeforeResult : @collections::keep_prefix#s6.precondition.2@ := by
  iterate 9 intro
  intro bounds splice
  intros
  rw [Int.sub_add_cancel, ← splice]
  exact bounds.2

theorem keepRecursiveDomain : @collections::keep_prefix#s7.precondition.1@ := by
  intros
  omega

theorem keepRecursiveSplice : @collections::keep_prefix#s7.precondition.2@ := by
  intros
  assumption

theorem keepRecursiveValid : @collections::keep_prefix#s7.precondition.3@ := by
  intros
  assumption

theorem keepDecrease : @collections::keep_prefix#s7.termination.1@ := by
  intros
  omega

theorem keepEmptyDomain : @collections::keep_prefix#s8.precondition.1@ := by
  intros
  omega

theorem keepEmptySplice : @collections::keep_prefix#s8.precondition.2@ := by
  intros
  assumption

theorem keepEmptyValid : @collections::keep_prefix#s8.precondition.3@ := by
  intros
  assumption

theorem keepEmptyDecrease : @collections::keep_prefix#s8.termination.1@ := by
  intros
  omega

theorem keepOriginalStep : @collections::keep_prefix#s9.precondition.1@ := by
  intros
  omega

theorem keepResultStep : @collections::keep_prefix#s10.precondition.1@ := by
  intros
  omega

theorem keepPrefixValid : @collections::keep_prefix#d.lemma.1@ := by
  intro a z n i b m _ _ _ _ splice _ branches base _ _
  intro _ hash missing step same prior _ _ empty _ _
  rcases branches with zero | nz
  · rw [zero]
    exact base zero
  · apply (step nz).mpr
    rw [splice, same nz, empty nz]
    exact ⟨⟨hash nz, missing nz⟩, prior nz⟩

theorem keepPrefixFold : @collections::keep_prefix#d.lemma.2@ := by
  intro a z n i b m _ _ _ _ splice _ branches _ source target
  intro _ _ _ _ same _ prior _ _ appendA appendZ
  rcases branches with zero | nz
  · rw [zero, target zero, source zero]
  · have left := appendZ nz
    have right := appendA nz
    rw [Int.sub_add_cancel] at left right
    rw [left, right, prior nz, splice, same nz]

run_cmd do
  checkNativeProofAxioms ``keepLeft
  checkNativeProofAxioms ``keepRight
  checkNativeProofAxioms ``keepOriginalDomain
  checkNativeProofAxioms ``keepResultDomain
  checkNativeProofAxioms ``keepResultFoldDomain
  checkNativeProofAxioms ``keepOriginalFoldDomain
  checkNativeProofAxioms ``keepLastIndex
  checkNativeProofAxioms ``keepLastValid
  checkNativeProofAxioms ``keepStepDomain
  checkNativeProofAxioms ``keepBeforeIndex
  checkNativeProofAxioms ``keepBeforeResult
  checkNativeProofAxioms ``keepRecursiveDomain
  checkNativeProofAxioms ``keepRecursiveSplice
  checkNativeProofAxioms ``keepRecursiveValid
  checkNativeProofAxioms ``keepDecrease
  checkNativeProofAxioms ``keepEmptyDomain
  checkNativeProofAxioms ``keepEmptySplice
  checkNativeProofAxioms ``keepEmptyValid
  checkNativeProofAxioms ``keepEmptyDecrease
  checkNativeProofAxioms ``keepOriginalStep
  checkNativeProofAxioms ``keepResultStep
  checkNativeProofAxioms ``keepPrefixValid
  checkNativeProofAxioms ``keepPrefixFold

-- At the removed entry the fresh insert cancels. Later keys stay distinct.

theorem eraseLeft : @collections::erase_prefix#d.spec_wf.1@ := by
  intros
  omega

theorem eraseRight : @collections::erase_prefix#d.spec_wf.2@ := by
  intros
  omega

theorem eraseOriginalDomain : @collections::erase_prefix#d.spec_wf.3@ := by
  intros
  omega

theorem eraseSelectedIndex : @collections::erase_prefix#d.spec_wf.4@ := by
  intros
  omega

theorem eraseResultDomain : @collections::erase_prefix#d.spec_wf.5@ := by
  intros
  omega

theorem eraseResultFoldDomain : @collections::erase_prefix#d.spec_wf.6@ := by
  intros
  omega

theorem eraseOriginalFoldDomain : @collections::erase_prefix#d.spec_wf.7@ := by
  intros
  omega

theorem eraseRemovedKeyIndex : @collections::erase_prefix#d.spec_wf.8@ := by
  intros
  omega

theorem eraseLastIndex : @collections::erase_prefix#s0.precondition.1@ := by
  intros
  omega

theorem eraseLastValid : @collections::erase_prefix#s0.precondition.2@ := by
  intros
  rw [Int.sub_add_cancel]
  assumption

theorem eraseSourceStep : @collections::erase_prefix#s1.precondition.1@ := by
  intros
  omega

theorem eraseKeptDomain : @collections::erase_prefix#s3.precondition.1@ := by
  intros
  omega

theorem eraseKeptSplice : @collections::erase_prefix#s3.precondition.2@ := by
  intros
  assumption

theorem eraseKeptValid : @collections::erase_prefix#s3.precondition.3@ := by
  iterate 17 intro
  intro selected
  rw [selected]
  assumption

theorem eraseLookupKey : @collections::erase_prefix#s4.spec_wf.1@ := by
  intros
  omega

theorem eraseLookupDomain : @collections::erase_prefix#s4.precondition.1@ := by
  intros
  omega

theorem eraseLookupFresh : @collections::erase_prefix#s4.precondition.2@ := by
  iterate 15 intro
  intro fresh _ selected _ _
  rw [selected]
  exact fresh

theorem eraseLookupBase : @collections::erase_prefix#s4.precondition.3@ := by
  intros
  assumption

theorem eraseCancelDomain : @collections::erase_prefix#s5.spec_wf.1@ := by
  intros
  omega

theorem eraseCancelKey : @collections::erase_prefix#s5.spec_wf.2@ := by
  intros
  omega

theorem eraseCancelValue : @collections::erase_prefix#s5.spec_wf.3@ := by
  intros
  omega

theorem eraseCancelFresh : @collections::erase_prefix#s5.precondition.1@ := by
  intros
  assumption

theorem eraseEarlierDomain : @collections::erase_prefix#s6.precondition.1@ := by
  intros
  omega

theorem eraseDistinctLast : @collections::erase_prefix#s7.spec_wf.1@ := by
  intros
  omega

theorem eraseDistinctSelected : @collections::erase_prefix#s7.spec_wf.2@ := by
  intros
  omega

theorem eraseDistinctKeys : @collections::erase_prefix#s7.assert.1@ := by
  iterate 15 intro
  intro absent _ _ present same
  rw [same] at absent
  exact absent present

theorem eraseAfterIndex : @collections::erase_prefix#s8.precondition.1@ := by
  intros
  omega

theorem eraseAfterResult : @collections::erase_prefix#s8.precondition.2@ := by
  iterate 9 intro
  intro bounds splice
  intros
  rw [← splice]
  exact bounds.2

theorem eraseRecursiveDomain : @collections::erase_prefix#s9.precondition.1@ := by
  intros
  omega

theorem eraseRecursiveSplice : @collections::erase_prefix#s9.precondition.2@ := by
  intros
  assumption

theorem eraseRecursiveValid : @collections::erase_prefix#s9.precondition.3@ := by
  intros
  assumption

theorem eraseRecursiveAbsent : @collections::erase_prefix#s9.precondition.4@ := by
  intros
  assumption

theorem eraseDecrease : @collections::erase_prefix#s9.termination.1@ := by
  intros
  omega

theorem eraseEmptyKey : @collections::erase_prefix#s10.spec_wf.1@ := by
  intros
  omega

theorem eraseEmptyDomain : @collections::erase_prefix#s11.precondition.1@ := by
  intros
  omega

theorem eraseEmptySplice : @collections::erase_prefix#s11.precondition.2@ := by
  intros
  assumption

theorem eraseEmptyValid : @collections::erase_prefix#s11.precondition.3@ := by
  intros
  assumption

theorem eraseEmptyAbsent : @collections::erase_prefix#s11.precondition.4@ := by
  intros
  assumption

theorem eraseEmptyDecrease : @collections::erase_prefix#s11.termination.1@ := by
  intros
  omega

theorem absentDomain : @collections::erase_prefix#s12.spec_wf.1@ := by
  intros
  omega

theorem absentSelected : @collections::erase_prefix#s12.spec_wf.2@ := by
  intros
  omega

theorem absentLast : @collections::erase_prefix#s12.spec_wf.3@ := by
  intros
  omega

theorem absentDistinct : @collections::erase_prefix#s12.precondition.1@ := by
  iterate 19 intro
  intro different
  intros
  exact Ne.symm different

theorem absentOriginal : @collections::erase_prefix#s12.precondition.2@ := by
  intros
  assumption

theorem eraseStepDomain : @collections::erase_prefix#s13.precondition.1@ := by
  intros
  omega

theorem eraseStepIndex : @collections::erase_prefix#s14.precondition.1@ := by
  intros
  omega

theorem eraseCommuteDomain : @collections::erase_prefix#s15.spec_wf.1@ := by
  intros
  omega

theorem eraseCommuteKey : @collections::erase_prefix#s15.spec_wf.2@ := by
  intros
  omega

theorem eraseCommuteValue : @collections::erase_prefix#s15.spec_wf.3@ := by
  intros
  omega

theorem eraseCommuteRemoved : @collections::erase_prefix#s15.spec_wf.4@ := by
  intros
  omega

theorem eraseCommuteDistinct : @collections::erase_prefix#s15.precondition.1@ := by
  intros
  assumption

theorem erasePrefixValid : @collections::erase_prefix#d.lemma.1@ := by
  intro a z n i b m _ _ _ _ splice _ _ _ hash _ _ branches
  intro kept _ _ _ _ _ shifted prior _ _ _ empty fresh step _ _
  rcases branches with last | earlier
  · rw [← last]
    exact kept last
  · apply (step earlier).mpr
    rw [splice, shifted earlier, empty earlier]
    exact ⟨⟨hash, fresh earlier⟩, prior earlier⟩

theorem erasePrefixFold : @collections::erase_prefix#d.lemma.2@ := by
  intro a z n i b m _ _ _ _ splice _ _ _ _ _ source branches
  intro _ kept _ cancel _ _ shifted _ prior _ _ _ _ _ target commute
  rw [Int.sub_add_cancel] at source
  rw [source]
  rcases branches with last | earlier
  · rw [← last, kept last, cancel last]
  · have append := target earlier
    rw [show n - 2 + 1 = n - 1 by omega, show n - 2 = n - 1 - 1 by omega] at append
    rw [append, prior earlier, splice, shifted earlier, commute earlier]

run_cmd do
  checkNativeProofAxioms ``eraseLeft
  checkNativeProofAxioms ``eraseRight
  checkNativeProofAxioms ``eraseOriginalDomain
  checkNativeProofAxioms ``eraseSelectedIndex
  checkNativeProofAxioms ``eraseResultDomain
  checkNativeProofAxioms ``eraseResultFoldDomain
  checkNativeProofAxioms ``eraseOriginalFoldDomain
  checkNativeProofAxioms ``eraseRemovedKeyIndex
  checkNativeProofAxioms ``eraseLastIndex
  checkNativeProofAxioms ``eraseLastValid
  checkNativeProofAxioms ``eraseSourceStep
  checkNativeProofAxioms ``eraseKeptDomain
  checkNativeProofAxioms ``eraseKeptSplice
  checkNativeProofAxioms ``eraseKeptValid
  checkNativeProofAxioms ``eraseLookupKey
  checkNativeProofAxioms ``eraseLookupDomain
  checkNativeProofAxioms ``eraseLookupFresh
  checkNativeProofAxioms ``eraseLookupBase
  checkNativeProofAxioms ``eraseCancelDomain
  checkNativeProofAxioms ``eraseCancelKey
  checkNativeProofAxioms ``eraseCancelValue
  checkNativeProofAxioms ``eraseCancelFresh
  checkNativeProofAxioms ``eraseEarlierDomain
  checkNativeProofAxioms ``eraseDistinctLast
  checkNativeProofAxioms ``eraseDistinctSelected
  checkNativeProofAxioms ``eraseDistinctKeys
  checkNativeProofAxioms ``eraseAfterIndex
  checkNativeProofAxioms ``eraseAfterResult
  checkNativeProofAxioms ``eraseRecursiveDomain
  checkNativeProofAxioms ``eraseRecursiveSplice
  checkNativeProofAxioms ``eraseRecursiveValid
  checkNativeProofAxioms ``eraseRecursiveAbsent
  checkNativeProofAxioms ``eraseDecrease
  checkNativeProofAxioms ``eraseEmptyKey
  checkNativeProofAxioms ``eraseEmptyDomain
  checkNativeProofAxioms ``eraseEmptySplice
  checkNativeProofAxioms ``eraseEmptyValid
  checkNativeProofAxioms ``eraseEmptyAbsent
  checkNativeProofAxioms ``eraseEmptyDecrease
  checkNativeProofAxioms ``absentDomain
  checkNativeProofAxioms ``absentSelected
  checkNativeProofAxioms ``absentLast
  checkNativeProofAxioms ``absentDistinct
  checkNativeProofAxioms ``absentOriginal
  checkNativeProofAxioms ``eraseStepDomain
  checkNativeProofAxioms ``eraseStepIndex
  checkNativeProofAxioms ``eraseCommuteDomain
  checkNativeProofAxioms ``eraseCommuteKey
  checkNativeProofAxioms ``eraseCommuteValue
  checkNativeProofAxioms ``eraseCommuteRemoved
  checkNativeProofAxioms ``eraseCommuteDistinct
  checkNativeProofAxioms ``erasePrefixValid
  checkNativeProofAxioms ``erasePrefixFold

-- At each bucket, split on whether it precedes, contains or follows the deletion.

theorem levelOriginalDomain : @collections::erase_level#d.spec_wf.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem levelHashDomain : @collections::erase_level#d.spec_wf.2@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem levelSelectedIndex : @collections::erase_level#d.spec_wf.3@ := by
  intros
  assumption

theorem levelLeft : @collections::erase_level#d.spec_wf.4@ := by
  iterate 15 intro
  intro index same
  have h := (index same).1
  exact ⟨by decide, h.1, Int.le_of_lt h.2⟩

theorem levelRight : @collections::erase_level#d.spec_wf.5@ := by
  iterate 15 intro
  intro index same
  have h := (index same).1
  exact ⟨Int.add_nonneg h.1 (by decide), h.2, Int.le_refl _⟩

theorem levelResultDomain : @collections::erase_level#d.spec_wf.6@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem levelMissingDomain : @collections::erase_level#d.spec_wf.7@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem levelBeforeResult : @collections::erase_level#d.spec_wf.8@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem levelBeforeOriginal : @collections::erase_level#d.spec_wf.9@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem levelAfterResult : @collections::erase_level#d.spec_wf.10@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem levelAfterOriginal : @collections::erase_level#d.spec_wf.11@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem levelLengthIndex : @collections::erase_level#s1.precondition.1@ := by
  iterate 15 intro
  intro index _ _ _ _ same
  exact (index same).1

theorem levelPrefixDomain : @collections::erase_level#s2.precondition.1@ := by
  iterate 15 intro
  intro index splice _ _ _ same size
  rw [splice same, size]
  exact ⟨⟨(index same).1, Int.le_refl _⟩, Int.le_refl _⟩

theorem levelPrefixSplice : @collections::erase_level#s2.precondition.2@ := by
  iterate 16 intro
  intro splice _ _ _ same _
  exact splice same

theorem levelPrefixValid : @collections::erase_level#s2.precondition.3@ := by
  intros
  assumption

theorem levelPrefixAbsent : @collections::erase_level#s2.precondition.4@ := by
  iterate 15 intro
  intro index _ _ incoming _ same _
  rw [(index same).2]
  exact (incoming (Int.le_of_eq same.symm)).1

theorem levelCommuteDomain : @collections::erase_level#s4.precondition.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem levelCommuteValid : @collections::erase_level#s4.precondition.2@ := by
  intros
  assumption

theorem levelCommuteHash : @collections::erase_level#s4.precondition.3@ := by
  iterate 14 intro
  intro hash _ _ _ _ _ other _
  rw [hash]
  exact other

theorem levelLookupDomain : @collections::erase_level#s5.precondition.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem levelLookupValid : @collections::erase_level#s5.precondition.2@ := by
  intros
  assumption

theorem levelLookupHash : @collections::erase_level#s5.precondition.3@ := by
  iterate 14 intro
  intro hash _ _ _ _ _ other _
  rw [hash]
  exact other

theorem levelValid : @collections::erase_level#d.lemma.1@ := by
  iterate 13 intro
  intro valid _ _ splice unchanged _ _ branches size erased _ _ _ _ _
  rcases branches with same | other
  · rw [splice same, size same]
    exact erased same
  · rw [unchanged other]
    exact valid

theorem levelBefore : @collections::erase_level#d.lemma.2@ := by
  iterate 17 intro
  intro unchanged incoming _ _ _ _ _ _ _ _ absent before
  have other := Int.ne_of_gt before
  have ready := incoming (Int.le_of_lt before)
  refine ⟨fun present => ready.1 ((absent other (Int.not_lt_of_ge (Int.le_of_lt before))).mp present), ?_⟩
  rw [unchanged other, ready.2]

theorem levelAfter : @collections::erase_level#d.lemma.3@ := by
  intro a z q b i j m x _ _ _ _ _ _ _ index splice unchanged incoming removed
  intro branches size _ erased _ commute _ _ reached
  rcases branches with same | other
  · rw [splice same, size same, (incoming (Int.le_of_eq same.symm)).2, erased same, (index same).2]
  · have after : b < j := by omega
    rw [unchanged other, removed after, commute other after]

run_cmd do
  checkNativeProofAxioms ``levelOriginalDomain
  checkNativeProofAxioms ``levelHashDomain
  checkNativeProofAxioms ``levelSelectedIndex
  checkNativeProofAxioms ``levelLeft
  checkNativeProofAxioms ``levelRight
  checkNativeProofAxioms ``levelResultDomain
  checkNativeProofAxioms ``levelMissingDomain
  checkNativeProofAxioms ``levelBeforeResult
  checkNativeProofAxioms ``levelBeforeOriginal
  checkNativeProofAxioms ``levelAfterResult
  checkNativeProofAxioms ``levelAfterOriginal
  checkNativeProofAxioms ``levelLengthIndex
  checkNativeProofAxioms ``levelPrefixDomain
  checkNativeProofAxioms ``levelPrefixSplice
  checkNativeProofAxioms ``levelPrefixValid
  checkNativeProofAxioms ``levelPrefixAbsent
  checkNativeProofAxioms ``levelCommuteDomain
  checkNativeProofAxioms ``levelCommuteValid
  checkNativeProofAxioms ``levelCommuteHash
  checkNativeProofAxioms ``levelLookupDomain
  checkNativeProofAxioms ``levelLookupValid
  checkNativeProofAxioms ``levelLookupHash
  checkNativeProofAxioms ``levelValid
  checkNativeProofAxioms ``levelBefore
  checkNativeProofAxioms ``levelAfter

end NativeProof.CollectionPrefixLemmas
