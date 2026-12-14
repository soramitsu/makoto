-- A replacement preserves validity. Prefixes containing its key observe the new value.
namespace NativeProof.CollectionReplaceLemmas
open Makoto.Seq

-- Check reads of the replaced entry and of each prefix on the recursive path.

theorem newIndex : @collections::replaced_chain#d.spec_wf.1@ := by
  iterate 9 intro
  intro index
  rw [index.2]
  exact index.1

theorem writeIndex : @collections::replaced_chain#d.spec_wf.2@ := by
  iterate 9 intro
  intro index
  exact index.1

theorem newKeyIndex : @collections::replaced_chain#d.spec_wf.3@ := by
  iterate 9 intro
  intro index _
  rw [index.2]
  exact index.1

theorem oldKeyIndex : @collections::replaced_chain#d.spec_wf.4@ := by
  iterate 9 intro
  intro index _ _
  exact index.1

theorem oldValidLength : @collections::replaced_chain#d.spec_wf.5@ := by
  iterate 12 intro
  intro bounded
  exact bounded

theorem newValidLength : @collections::replaced_chain#d.spec_wf.6@ := by
  iterate 9 intro
  intro index _ _ bounded _
  rw [index.2]
  exact bounded

theorem shorterNewLength : @collections::replaced_chain#d.spec_wf.7@ := by
  iterate 9 intro
  intro index _ _ bounded _ _ _
  rw [index.2]
  exact bounded

theorem shorterOldLength : @collections::replaced_chain#d.spec_wf.8@ := by
  iterate 12 intro
  intro bounded
  intros
  exact bounded

theorem changedNewLength : @collections::replaced_chain#d.spec_wf.9@ := by
  iterate 9 intro
  intro index _ _ bounded
  intros
  rw [index.2]
  exact bounded

theorem changedOldLength : @collections::replaced_chain#d.spec_wf.10@ := by
  iterate 12 intro
  intro bounded
  intros
  exact bounded

theorem changedKeyIndex : @collections::replaced_chain#d.spec_wf.11@ := by
  iterate 9 intro
  intro index
  intros
  exact index.1

theorem changedValueIndex : @collections::replaced_chain#d.spec_wf.12@ := by
  iterate 9 intro
  intro index
  intros
  rw [index.2]
  exact index.1

-- Both recursive calls use the same shorter prefix. One starts from the empty map.

theorem oldLast : @collections::replaced_chain#s4.precondition.1@ := by
  intros
  omega

theorem oldValidStep : @collections::replaced_chain#s4.precondition.2@ := by
  intros
  rw [Int.sub_add_cancel]
  assumption

theorem newStep : @collections::replaced_chain#s5.precondition.1@ := by
  intros
  omega

theorem prefixIndex : @collections::replaced_chain#s7.precondition.1@ := by
  iterate 10 intro
  intro given
  intros
  exact given

theorem prefixUpdate : @collections::replaced_chain#s7.precondition.2@ := by
  iterate 11 intro
  intro given
  intros
  exact given

theorem prefixKey : @collections::replaced_chain#s7.precondition.3@ := by
  iterate 12 intro
  intro given
  intros
  exact given

theorem prefixLength : @collections::replaced_chain#s7.precondition.4@ := by
  intros
  omega

theorem prefixValid : @collections::replaced_chain#s7.precondition.5@ := by
  iterate 16 intro
  intro given
  intros
  exact given

theorem prefixDecrease : @collections::replaced_chain#s7.termination.1@ := by
  intros
  omega

theorem emptyIndex : @collections::replaced_chain#s8.precondition.1@ := by
  iterate 10 intro
  intro given
  intros
  exact given

theorem emptyUpdate : @collections::replaced_chain#s8.precondition.2@ := by
  iterate 11 intro
  intro given
  intros
  exact given

theorem emptyKey : @collections::replaced_chain#s8.precondition.3@ := by
  iterate 12 intro
  intro given
  intros
  exact given

theorem emptyLength : @collections::replaced_chain#s8.precondition.4@ := by
  intros
  omega

theorem emptyValid : @collections::replaced_chain#s8.precondition.5@ := by
  iterate 16 intro
  intro given
  intros
  exact given

theorem emptyDecrease : @collections::replaced_chain#s8.termination.1@ := by
  intros
  omega

theorem oldFoldStep : @collections::replaced_chain#s9.precondition.1@ := by
  intros
  omega

theorem newFoldStep : @collections::replaced_chain#s10.precondition.1@ := by
  intros
  omega

-- At the tail, the earlier entries stay the same. The new write overrides the old value.

theorem hitNewPrefix : @collections::replaced_chain#s12.spec_wf.1@ := by
  intros
  omega

theorem hitOldPrefix : @collections::replaced_chain#s12.spec_wf.2@ := by
  intros
  omega

theorem hitSameFold : @collections::replaced_chain#s12.assert.1@ := by
  iterate 23 intro
  intro ih
  iterate 6 intro
  intro position
  exact ih (Int.le_of_eq position.symm)

theorem hitNewEmpty : @collections::replaced_chain#s13.spec_wf.1@ := by
  intros
  omega

theorem hitOldEmpty : @collections::replaced_chain#s13.spec_wf.2@ := by
  intros
  omega

theorem hitSameEmptyFold : @collections::replaced_chain#s13.assert.1@ := by
  iterate 26 intro
  intro ih _ _ _ position _
  exact ih (Int.le_of_eq position.symm)

theorem overwritePrefix : @collections::replaced_chain#s14.spec_wf.1@ := by
  intros
  omega

theorem overwriteKey : @collections::replaced_chain#s14.spec_wf.2@ := by
  iterate 10 intro
  intro index
  intros
  exact index.1

theorem overwriteValue : @collections::replaced_chain#s14.spec_wf.3@ := by
  iterate 10 intro
  intro index
  intros
  rw [index.2]
  exact index.1

theorem overwritePrevious : @collections::replaced_chain#s14.spec_wf.4@ := by
  iterate 10 intro
  intro index
  intros
  exact index.1

theorem hitValidLength : @collections::replaced_chain#s15.spec_wf.1@ := by
  iterate 10 intro
  intro index _ _ bounded
  intros
  rw [index.2]
  exact bounded

theorem hitValid : @collections::replaced_chain#s15.assert.1@ := by
  iterate 12 intro
  intro key
  iterate 4 intro
  intro placed fresh step emptyDef _ valid
  iterate 7 intro
  intro hit _ same _
  apply step.mpr
  rw [emptyDef] at same
  rw [← hit, key, hit, same]
  exact ⟨⟨placed, fresh⟩, valid⟩

theorem hitNewLength : @collections::replaced_chain#s16.spec_wf.1@ := by
  iterate 10 intro
  intro index _ _ bounded
  intros
  rw [index.2]
  exact bounded

theorem hitOldLength : @collections::replaced_chain#s16.spec_wf.2@ := by
  iterate 13 intro
  intro bounded
  intros
  exact bounded

theorem hitKeyIndex : @collections::replaced_chain#s16.spec_wf.3@ := by
  iterate 10 intro
  intro index
  intros
  exact index.1

theorem hitValueIndex : @collections::replaced_chain#s16.spec_wf.4@ := by
  iterate 10 intro
  intro index
  intros
  rw [index.2]
  exact index.1

theorem hitFold : @collections::replaced_chain#s16.assert.1@ := by
  iterate 12 intro
  intro key
  iterate 15 intro
  intro old new hit same _ overwrite _
  rw [Int.sub_add_cancel] at old new
  rw [hit] at key overwrite ⊢
  rw [new, old, key, same, overwrite]

-- When another entry changes, the last entry is untouched.

theorem missValueIndex : @collections::replaced_chain#s17.spec_wf.1@ := by
  iterate 10 intro
  intro index
  intros
  rw [index.2]
  exact index.1

theorem otherIndex : @collections::replaced_chain#s17.precondition.1@ := by
  iterate 10 intro
  intro index
  intros
  exact index.1

theorem otherTail : @collections::replaced_chain#s17.precondition.2@ := by
  intros
  omega

theorem otherDifferent : @collections::replaced_chain#s17.precondition.3@ := by
  intros
  assumption

theorem missNewTail : @collections::replaced_chain#s18.spec_wf.1@ := by
  intros
  omega

theorem missOldTail : @collections::replaced_chain#s18.spec_wf.2@ := by
  intros
  omega

theorem missSameTail : @collections::replaced_chain#s18.assert.1@ := by
  iterate 11 intro
  intro updated
  iterate 19 intro
  intro other
  rw [updated, other]

-- An earlier replacement commutes with the last write because the two keys differ.

theorem withinPrefix : @collections::replaced_chain#s20.precondition.1@ := by
  intros
  omega

theorem distinctIndex : @collections::replaced_chain#s21.spec_wf.1@ := by
  iterate 10 intro
  intro index
  intros
  exact index.1

theorem distinctTail : @collections::replaced_chain#s21.spec_wf.2@ := by
  intros
  omega

theorem distinctKeys : @collections::replaced_chain#s21.assert.1@ := by
  iterate 18 intro
  intro fresh
  iterate 15 intro
  intro present
  intro equal
  rw [equal] at present
  exact fresh present

theorem lastKeyIndex : @collections::replaced_chain#s22.spec_wf.1@ := by
  intros
  omega

theorem lastValueIndex : @collections::replaced_chain#s23.spec_wf.1@ := by
  intros
  omega

theorem earlierNewPrefix : @collections::replaced_chain#s24.spec_wf.1@ := by
  intros
  omega

theorem earlierOldPrefix : @collections::replaced_chain#s24.spec_wf.2@ := by
  intros
  omega

theorem earlierKeyIndex : @collections::replaced_chain#s24.spec_wf.3@ := by
  iterate 12 intro
  intro index
  intros
  exact index.1

theorem earlierValueIndex : @collections::replaced_chain#s24.spec_wf.4@ := by
  iterate 12 intro
  intro index
  intros
  rw [index.2]
  exact index.1

theorem earlierInsert : @collections::replaced_chain#s24.assert.1@ := by
  iterate 26 intro
  intro ih
  iterate 8 intro
  intro earlier
  intros
  exact ih earlier

theorem earlierNewEmpty : @collections::replaced_chain#s25.spec_wf.1@ := by
  intros
  omega

theorem earlierOldEmpty : @collections::replaced_chain#s25.spec_wf.2@ := by
  intros
  omega

theorem earlierEmptyKeyIndex : @collections::replaced_chain#s25.spec_wf.3@ := by
  iterate 12 intro
  intro index
  intros
  exact index.1

theorem earlierEmptyValueIndex : @collections::replaced_chain#s25.spec_wf.4@ := by
  iterate 12 intro
  intro index
  intros
  rw [index.2]
  exact index.1

theorem earlierInsertEmpty : @collections::replaced_chain#s25.assert.1@ := by
  iterate 29 intro
  intro ih
  iterate 5 intro
  intro earlier
  intros
  exact ih earlier

theorem commutePrefix : @collections::replaced_chain#s26.spec_wf.1@ := by
  intros
  omega

theorem commuteKeyIndex : @collections::replaced_chain#s26.spec_wf.2@ := by
  iterate 12 intro
  intro index
  intros
  exact index.1

theorem commuteValueIndex : @collections::replaced_chain#s26.spec_wf.3@ := by
  iterate 12 intro
  intro index
  intros
  rw [index.2]
  exact index.1

theorem commuteKeys : @collections::replaced_chain#s26.precondition.1@ := by
  iterate 37 intro
  intro different key
  intros
  rw [key]
  exact different

theorem unrelatedPrefix : @collections::replaced_chain#s27.spec_wf.1@ := by
  intros
  omega

theorem unrelatedKeyIndex : @collections::replaced_chain#s27.spec_wf.2@ := by
  iterate 12 intro
  intro index
  intros
  exact index.1

theorem unrelatedValueIndex : @collections::replaced_chain#s27.spec_wf.3@ := by
  iterate 12 intro
  intro index
  intros
  rw [index.2]
  exact index.1

theorem unrelatedKeys : @collections::replaced_chain#s27.precondition.1@ := by
  iterate 37 intro
  intro different key
  intros
  rw [key]
  exact different

theorem earlierValidLength : @collections::replaced_chain#s28.spec_wf.1@ := by
  iterate 12 intro
  intro index _ _ bounded
  intros
  rw [index.2]
  exact bounded

theorem earlierValid : @collections::replaced_chain#s28.assert.1@ := by
  iterate 19 intro
  intro placed fresh step emptyDef _ valid
  iterate 9 intro
  intro tail _ _ _ key
  iterate 4 intro
  intro fold _ _ preserves
  apply step.mpr
  rw [emptyDef] at fold preserves
  rw [key] at preserves
  rw [tail, fold, preserves]
  exact ⟨⟨placed, fresh⟩, valid⟩

theorem earlierNewLength : @collections::replaced_chain#s29.spec_wf.1@ := by
  iterate 12 intro
  intro index _ _ bounded
  intros
  rw [index.2]
  exact bounded

theorem earlierOldLength : @collections::replaced_chain#s29.spec_wf.2@ := by
  iterate 15 intro
  intro bounded
  intros
  exact bounded

theorem earlierFoldKeyIndex : @collections::replaced_chain#s29.spec_wf.3@ := by
  iterate 12 intro
  intro index
  intros
  exact index.1

theorem earlierFoldValueIndex : @collections::replaced_chain#s29.spec_wf.4@ := by
  iterate 12 intro
  intro index
  intros
  rw [index.2]
  exact index.1

theorem earlierFold : @collections::replaced_chain#s29.assert.1@ := by
  iterate 30 intro
  intro old new _ _ tail _ _ _ key _ value _ fold _ commute _ _ _
  rw [Int.sub_add_cancel] at old new
  rw [key, value] at commute
  rw [new, old, tail, fold, commute]

-- A replacement beyond the current prefix changes neither its fold nor its validity.

theorem laterNewPrefix : @collections::replaced_chain#s30.spec_wf.1@ := by
  intros
  omega

theorem laterOldPrefix : @collections::replaced_chain#s30.spec_wf.2@ := by
  intros
  omega

theorem laterSameFold : @collections::replaced_chain#s30.assert.1@ := by
  iterate 23 intro
  intro ih
  iterate 9 intro
  intro position
  exact ih (Int.le_of_not_gt position)

theorem laterNewEmpty : @collections::replaced_chain#s31.spec_wf.1@ := by
  intros
  omega

theorem laterOldEmpty : @collections::replaced_chain#s31.spec_wf.2@ := by
  intros
  omega

theorem laterSameEmptyFold : @collections::replaced_chain#s31.assert.1@ := by
  iterate 26 intro
  intro ih
  iterate 6 intro
  intro position _
  exact ih (Int.le_of_not_gt position)

theorem laterValidLength : @collections::replaced_chain#s32.spec_wf.1@ := by
  iterate 10 intro
  intro index _ _ bounded
  intros
  rw [index.2]
  exact bounded

theorem laterValid : @collections::replaced_chain#s32.assert.1@ := by
  iterate 17 intro
  intro placed fresh step emptyDef _ valid
  iterate 9 intro
  intro tail _ _ same
  apply step.mpr
  rw [emptyDef] at same
  rw [tail, same]
  exact ⟨⟨placed, fresh⟩, valid⟩

theorem laterNewLength : @collections::replaced_chain#s33.spec_wf.1@ := by
  iterate 10 intro
  intro index _ _ bounded
  intros
  rw [index.2]
  exact bounded

theorem laterOldLength : @collections::replaced_chain#s33.spec_wf.2@ := by
  iterate 13 intro
  intro bounded
  intros
  exact bounded

theorem laterFold : @collections::replaced_chain#s33.assert.1@ := by
  iterate 28 intro
  intro old new _ _ tail _ same _ _
  rw [Int.sub_add_cancel] at old new
  rw [new, old, tail, same]

-- Combine the zero, last, earlier and later cases at the original return obligations.

theorem replacedValid : @collections::replaced_chain#d.lemma.1@ := by
  iterate 17 intro
  intro branch base
  iterate 16 intro
  intro atEnd _ _ _ hitValid _ _ _ inside
  iterate 11 intro
  intro earlierValid _ _ _ laterValid _
  rcases branch with zero | more
  · rw [zero]
    exact base zero
  · rcases atEnd more with hit | miss
    · exact hitValid more hit
    · rcases inside more miss with earlier | later
      · exact earlierValid more miss earlier
      · exact laterValid more miss later

theorem beforeReplacement : @collections::replaced_chain#d.lemma.2@ := by
  iterate 17 intro
  intro branch _ oldZero newZero
  iterate 39 intro
  intro unchanged
  intro before
  rcases branch with zero | more
  · rw [zero, newZero zero, oldZero zero]
  · exact unchanged more (by omega) (by omega)

theorem includingReplacement : @collections::replaced_chain#d.lemma.3@ := by
  iterate 12 intro
  intro index
  iterate 4 intro
  intro branch
  iterate 17 intro
  intro atEnd
  iterate 4 intro
  intro hitFold
  iterate 15 intro
  intro earlierFold
  iterate 4 intro
  intro within
  rcases branch with zero | more
  · omega
  · rcases atEnd more with hit | miss
    · exact hitFold more hit
    · exact earlierFold more miss (by omega)

run_cmd do
  checkNativeProofAxioms ``newIndex
  checkNativeProofAxioms ``writeIndex
  checkNativeProofAxioms ``newKeyIndex
  checkNativeProofAxioms ``oldKeyIndex
  checkNativeProofAxioms ``oldValidLength
  checkNativeProofAxioms ``newValidLength
  checkNativeProofAxioms ``shorterNewLength
  checkNativeProofAxioms ``shorterOldLength
  checkNativeProofAxioms ``changedNewLength
  checkNativeProofAxioms ``changedOldLength
  checkNativeProofAxioms ``changedKeyIndex
  checkNativeProofAxioms ``changedValueIndex
  checkNativeProofAxioms ``oldLast
  checkNativeProofAxioms ``oldValidStep
  checkNativeProofAxioms ``newStep
  checkNativeProofAxioms ``prefixIndex
  checkNativeProofAxioms ``prefixUpdate
  checkNativeProofAxioms ``prefixKey
  checkNativeProofAxioms ``prefixLength
  checkNativeProofAxioms ``prefixValid
  checkNativeProofAxioms ``prefixDecrease
  checkNativeProofAxioms ``emptyIndex
  checkNativeProofAxioms ``emptyUpdate
  checkNativeProofAxioms ``emptyKey
  checkNativeProofAxioms ``emptyLength
  checkNativeProofAxioms ``emptyValid
  checkNativeProofAxioms ``emptyDecrease
  checkNativeProofAxioms ``oldFoldStep
  checkNativeProofAxioms ``newFoldStep
  checkNativeProofAxioms ``hitNewPrefix
  checkNativeProofAxioms ``hitOldPrefix
  checkNativeProofAxioms ``hitSameFold
  checkNativeProofAxioms ``hitNewEmpty
  checkNativeProofAxioms ``hitOldEmpty
  checkNativeProofAxioms ``hitSameEmptyFold
  checkNativeProofAxioms ``overwritePrefix
  checkNativeProofAxioms ``overwriteKey
  checkNativeProofAxioms ``overwriteValue
  checkNativeProofAxioms ``overwritePrevious
  checkNativeProofAxioms ``hitValidLength
  checkNativeProofAxioms ``hitValid
  checkNativeProofAxioms ``hitNewLength
  checkNativeProofAxioms ``hitOldLength
  checkNativeProofAxioms ``hitKeyIndex
  checkNativeProofAxioms ``hitValueIndex
  checkNativeProofAxioms ``hitFold
  checkNativeProofAxioms ``missValueIndex
  checkNativeProofAxioms ``otherIndex
  checkNativeProofAxioms ``otherTail
  checkNativeProofAxioms ``otherDifferent
  checkNativeProofAxioms ``missNewTail
  checkNativeProofAxioms ``missOldTail
  checkNativeProofAxioms ``missSameTail
  checkNativeProofAxioms ``withinPrefix
  checkNativeProofAxioms ``distinctIndex
  checkNativeProofAxioms ``distinctTail
  checkNativeProofAxioms ``distinctKeys
  checkNativeProofAxioms ``lastKeyIndex
  checkNativeProofAxioms ``lastValueIndex
  checkNativeProofAxioms ``earlierNewPrefix
  checkNativeProofAxioms ``earlierOldPrefix
  checkNativeProofAxioms ``earlierKeyIndex
  checkNativeProofAxioms ``earlierValueIndex
  checkNativeProofAxioms ``earlierInsert
  checkNativeProofAxioms ``earlierNewEmpty
  checkNativeProofAxioms ``earlierOldEmpty
  checkNativeProofAxioms ``earlierEmptyKeyIndex
  checkNativeProofAxioms ``earlierEmptyValueIndex
  checkNativeProofAxioms ``earlierInsertEmpty
  checkNativeProofAxioms ``commutePrefix
  checkNativeProofAxioms ``commuteKeyIndex
  checkNativeProofAxioms ``commuteValueIndex
  checkNativeProofAxioms ``commuteKeys
  checkNativeProofAxioms ``unrelatedPrefix
  checkNativeProofAxioms ``unrelatedKeyIndex
  checkNativeProofAxioms ``unrelatedValueIndex
  checkNativeProofAxioms ``unrelatedKeys
  checkNativeProofAxioms ``earlierValidLength
  checkNativeProofAxioms ``earlierValid
  checkNativeProofAxioms ``earlierNewLength
  checkNativeProofAxioms ``earlierOldLength
  checkNativeProofAxioms ``earlierFoldKeyIndex
  checkNativeProofAxioms ``earlierFoldValueIndex
  checkNativeProofAxioms ``earlierFold
  checkNativeProofAxioms ``laterNewPrefix
  checkNativeProofAxioms ``laterOldPrefix
  checkNativeProofAxioms ``laterSameFold
  checkNativeProofAxioms ``laterNewEmpty
  checkNativeProofAxioms ``laterOldEmpty
  checkNativeProofAxioms ``laterSameEmptyFold
  checkNativeProofAxioms ``laterValidLength
  checkNativeProofAxioms ``laterValid
  checkNativeProofAxioms ``laterNewLength
  checkNativeProofAxioms ``laterOldLength
  checkNativeProofAxioms ``laterFold
  checkNativeProofAxioms ``replacedValid
  checkNativeProofAxioms ``beforeReplacement
  checkNativeProofAxioms ``includingReplacement

end NativeProof.CollectionReplaceLemmas
