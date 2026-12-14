-- These are the original call sites, including all four recursive calls.
-- Reprove the two final conclusions from the bytes alone, independently
-- of the implications produced for the conditional branches.
namespace NativeProof.TextTransfer
open Makoto.Seq MakotoPkg.m_string NativeProof.TextContracts

theorem readSource : @string::transfer#d.spec_wf.1@ := by
  intros
  assumption

theorem readDestination : @string::transfer#d.spec_wf.2@ := by
  intros
  omega

theorem sourceSpan : @string::transfer#d.spec_wf.3@ := by
  intros
  omega

theorem suffixSpan : @string::transfer#d.spec_wf.4@ := by
  intros
  omega

theorem destinationSpan : @string::transfer#d.spec_wf.5@ := by
  intros
  omega

theorem scanIndex : @string::transfer#s1.precondition.1@ := by
  intros
  omega

theorem scanSuffix : @string::transfer#s1.precondition.2@ := by
  intro s t shift i _ _ _ _ _ valid _
  exact valid.1

run_cmd do
  checkNativeProofAxioms ``readSource
  checkNativeProofAxioms ``readDestination
  checkNativeProofAxioms ``sourceSpan
  checkNativeProofAxioms ``suffixSpan
  checkNativeProofAxioms ``destinationSpan
  checkNativeProofAxioms ``scanIndex
  checkNativeProofAxioms ``scanSuffix

-- Width 1. Check the source, the 1 copied byte and the recursive suffix.
theorem advanceIndex1 : @string::transfer#s3.precondition.1@ := by
  intros
  omega

theorem advanceWidth1 : @string::transfer#s3.precondition.2@ := by
  intro s t shift i _ _ _ _ _ valid
  intros
  exact ⟨valid.1, by omega⟩

theorem copyBounds1 : @string::transfer#s4.precondition.1@ := by
  intros
  omega

theorem copyBytes1 : @string::transfer#s4.precondition.2@ := by
  intro s t shift i _ _ _ copied
  intros
  exact copied i (by omega)

theorem sourceWidth1 : @string::transfer#s4.precondition.3@ := by
  intros
  assumption

theorem retainSpace1 : @string::transfer#s5.precondition.1@ := by
  intros
  assumption

theorem retainBytes1 : @string::transfer#s5.precondition.2@ := by
  intro s t shift i _ _ _ copied _ _ _ _ _ _ _ _
  exact copied

theorem nextIndex1 : @string::transfer#s5.precondition.3@ := by
  intros
  omega

theorem nextSpans1 : @string::transfer#s5.precondition.4@ := by
  intro s t shift i _ _ _ _ _ valid
  intros
  exact ⟨by assumption, valid.2⟩

theorem decrease1 : @string::transfer#s5.termination.1@ := by
  intros
  omega

theorem prependBounds1 : @string::transfer#s6.precondition.1@ := by
  intros
  omega

theorem prependSpan1 : @string::transfer#s6.precondition.2@ := by
  intros
  rw [Int.add_assoc]
  assumption

theorem destinationWidth1 : @string::transfer#s6.precondition.3@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``advanceIndex1
  checkNativeProofAxioms ``advanceWidth1
  checkNativeProofAxioms ``copyBounds1
  checkNativeProofAxioms ``copyBytes1
  checkNativeProofAxioms ``sourceWidth1
  checkNativeProofAxioms ``retainSpace1
  checkNativeProofAxioms ``retainBytes1
  checkNativeProofAxioms ``nextIndex1
  checkNativeProofAxioms ``nextSpans1
  checkNativeProofAxioms ``decrease1
  checkNativeProofAxioms ``prependBounds1
  checkNativeProofAxioms ``prependSpan1
  checkNativeProofAxioms ``destinationWidth1

-- Width 2. Check the source, the 2 copied bytes and the recursive suffix.
theorem advanceIndex2 : @string::transfer#s8.precondition.1@ := by
  intros
  omega

theorem advanceWidth2 : @string::transfer#s8.precondition.2@ := by
  intro s t shift i _ _ _ _ _ valid
  intros
  exact ⟨valid.1, by omega⟩

theorem copyBounds2 : @string::transfer#s9.precondition.1@ := by
  intros
  omega

theorem copyBytes2 : @string::transfer#s9.precondition.2@ := by
  intro s t shift i _ _ _ copied
  intros
  simp only [Int.add_assoc]
  repeat' constructor
  all_goals exact copied _ (by omega)

theorem sourceWidth2 : @string::transfer#s9.precondition.3@ := by
  intros
  assumption

theorem retainSpace2 : @string::transfer#s10.precondition.1@ := by
  intros
  assumption

theorem retainBytes2 : @string::transfer#s10.precondition.2@ := by
  intro s t shift i _ _ _ copied _ _ _ _ _ _ _ _ _
  exact copied

theorem nextIndex2 : @string::transfer#s10.precondition.3@ := by
  intros
  omega

theorem nextSpans2 : @string::transfer#s10.precondition.4@ := by
  intro s t shift i _ _ _ _ _ valid
  intros
  exact ⟨by assumption, valid.2⟩

theorem decrease2 : @string::transfer#s10.termination.1@ := by
  intros
  omega

theorem prependBounds2 : @string::transfer#s11.precondition.1@ := by
  intros
  omega

theorem prependSpan2 : @string::transfer#s11.precondition.2@ := by
  intros
  rw [Int.add_assoc]
  assumption

theorem destinationWidth2 : @string::transfer#s11.precondition.3@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``advanceIndex2
  checkNativeProofAxioms ``advanceWidth2
  checkNativeProofAxioms ``copyBounds2
  checkNativeProofAxioms ``copyBytes2
  checkNativeProofAxioms ``sourceWidth2
  checkNativeProofAxioms ``retainSpace2
  checkNativeProofAxioms ``retainBytes2
  checkNativeProofAxioms ``nextIndex2
  checkNativeProofAxioms ``nextSpans2
  checkNativeProofAxioms ``decrease2
  checkNativeProofAxioms ``prependBounds2
  checkNativeProofAxioms ``prependSpan2
  checkNativeProofAxioms ``destinationWidth2

-- Width 3. Check the source, the 3 copied bytes and the recursive suffix.
theorem advanceIndex3 : @string::transfer#s13.precondition.1@ := by
  intros
  omega

theorem advanceWidth3 : @string::transfer#s13.precondition.2@ := by
  intro s t shift i _ _ _ _ _ valid
  intros
  exact ⟨valid.1, by omega⟩

theorem copyBounds3 : @string::transfer#s14.precondition.1@ := by
  intros
  omega

theorem copyBytes3 : @string::transfer#s14.precondition.2@ := by
  intro s t shift i _ _ _ copied
  intros
  simp only [Int.add_assoc]
  repeat' constructor
  all_goals exact copied _ (by omega)

theorem sourceWidth3 : @string::transfer#s14.precondition.3@ := by
  intros
  assumption

theorem retainSpace3 : @string::transfer#s15.precondition.1@ := by
  intros
  assumption

theorem retainBytes3 : @string::transfer#s15.precondition.2@ := by
  intro s t shift i _ _ _ copied _ _ _ _ _ _ _ _ _ _
  exact copied

theorem nextIndex3 : @string::transfer#s15.precondition.3@ := by
  intros
  omega

theorem nextSpans3 : @string::transfer#s15.precondition.4@ := by
  intro s t shift i _ _ _ _ _ valid
  intros
  exact ⟨by assumption, valid.2⟩

theorem decrease3 : @string::transfer#s15.termination.1@ := by
  intros
  omega

theorem prependBounds3 : @string::transfer#s16.precondition.1@ := by
  intros
  omega

theorem prependSpan3 : @string::transfer#s16.precondition.2@ := by
  intros
  rw [Int.add_assoc]
  assumption

theorem destinationWidth3 : @string::transfer#s16.precondition.3@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``advanceIndex3
  checkNativeProofAxioms ``advanceWidth3
  checkNativeProofAxioms ``copyBounds3
  checkNativeProofAxioms ``copyBytes3
  checkNativeProofAxioms ``sourceWidth3
  checkNativeProofAxioms ``retainSpace3
  checkNativeProofAxioms ``retainBytes3
  checkNativeProofAxioms ``nextIndex3
  checkNativeProofAxioms ``nextSpans3
  checkNativeProofAxioms ``decrease3
  checkNativeProofAxioms ``prependBounds3
  checkNativeProofAxioms ``prependSpan3
  checkNativeProofAxioms ``destinationWidth3

-- Width 4. Check the source, the 4 copied bytes and the recursive suffix.
theorem advanceIndex4 : @string::transfer#s17.precondition.1@ := by
  intros
  omega

theorem advanceWidth4 : @string::transfer#s17.precondition.2@ := by
  intro s t shift i _ _ _ _ _ valid
  intros
  exact ⟨valid.1, by omega⟩

theorem copyBounds4 : @string::transfer#s18.precondition.1@ := by
  intros
  omega

theorem copyBytes4 : @string::transfer#s18.precondition.2@ := by
  intro s t shift i _ _ _ copied
  intros
  simp only [Int.add_assoc]
  repeat' constructor
  all_goals exact copied _ (by omega)

theorem sourceWidth4 : @string::transfer#s18.precondition.3@ := by
  intros
  omega

theorem retainSpace4 : @string::transfer#s19.precondition.1@ := by
  intros
  assumption

theorem retainBytes4 : @string::transfer#s19.precondition.2@ := by
  intro s t shift i _ _ _ copied _ _ _ _ _ _ _ _ _ _
  exact copied

theorem nextIndex4 : @string::transfer#s19.precondition.3@ := by
  intros
  omega

theorem nextSpans4 : @string::transfer#s19.precondition.4@ := by
  intro s t shift i _ _ _ _ _ valid
  intros
  exact ⟨by assumption, valid.2⟩

theorem decrease4 : @string::transfer#s19.termination.1@ := by
  intros
  omega

theorem prependBounds4 : @string::transfer#s20.precondition.1@ := by
  intros
  omega

theorem prependSpan4 : @string::transfer#s20.precondition.2@ := by
  intros
  rw [Int.add_assoc]
  assumption

theorem destinationWidth4 : @string::transfer#s20.precondition.3@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``advanceIndex4
  checkNativeProofAxioms ``advanceWidth4
  checkNativeProofAxioms ``copyBounds4
  checkNativeProofAxioms ``copyBytes4
  checkNativeProofAxioms ``sourceWidth4
  checkNativeProofAxioms ``retainSpace4
  checkNativeProofAxioms ``retainBytes4
  checkNativeProofAxioms ``nextIndex4
  checkNativeProofAxioms ``nextSpans4
  checkNativeProofAxioms ``decrease4
  checkNativeProofAxioms ``prependBounds4
  checkNativeProofAxioms ``prependSpan4
  checkNativeProofAxioms ``destinationWidth4

theorem transferValid : @string::transfer#d.lemma.1@ := by
  intro s t shift i bs bt space copied bounds valid
  intros
  refine prepend s t i (shift + i) bs bt bounds.1 bounds.2 (by omega) (by omega) ?_ valid.1 ?_
  · intro k lo hi
    rw [Int.add_assoc]
    exact (copied (i + k) ⟨by omega, hi⟩).symm
  · rw [show shift + i + (len s - i) = shift + len s by omega]
    exact valid.2

run_cmd do
  checkNativeProofAxioms ``transferValid

-- Append transfers the right side onto the empty suffix, then the left side.
theorem appendSize : @string::append_text#s1.assert.1@ := by
  intro a b s _ _ _ eq _
  rw [eq, len_concat]

theorem rightSource : @string::append_text#s3.spec_wf.1@ := by
  intros
  assumption

theorem rightDestination : @string::append_text#s3.spec_wf.2@ := by
  intro a b
  intros
  have := len_nonneg a
  omega

theorem rightRead : @string::append_text#s3.assert.1@ := by
  intro a b s k _ _ _ eq _ _ _ hk
  rw [eq, get_concat_right a b (by omega), show len a + k - len a = k by omega]

theorem rightSpace : @string::append_text#s4.precondition.1@ := by
  intro a b
  intros
  have := len_nonneg a
  omega

theorem rightCopy : @string::append_text#s4.precondition.2@ := by
  intro a b s _ _ _ _ _ _ _ copy
  exact copy

theorem rightStart : @string::append_text#s4.precondition.3@ := by
  intro a b
  intros
  exact ⟨Int.le_refl _, len_nonneg b⟩

theorem rightSpans : @string::append_text#s4.precondition.4@ := by
  intro a b s _ _ valid _ _ length suffix _
  rw [← length]
  exact ⟨valid.2, suffix⟩

theorem leftSource : @string::append_text#s5.spec_wf.1@ := by
  intros
  assumption

theorem leftDestination : @string::append_text#s5.spec_wf.2@ := by
  intro a b
  intros
  have := len_nonneg b
  omega

theorem leftRead : @string::append_text#s5.assert.1@ := by
  intro a b s k _ _ _ eq _ _ _ _ _ hk
  rw [eq, Int.zero_add, get_concat_left a b hk.2]

theorem leftSpace : @string::append_text#s6.precondition.1@ := by
  intro a b
  intros
  have := len_nonneg b
  omega

theorem leftCopy : @string::append_text#s6.precondition.2@ := by
  intro a b s _ _ _ _ _ _ _ _ _ copy
  exact copy

theorem leftStart : @string::append_text#s6.precondition.3@ := by
  intro a b
  intros
  exact ⟨Int.le_refl _, len_nonneg a⟩

theorem leftSpans : @string::append_text#s6.precondition.4@ := by
  intro a b s _ _ valid _ _ _ _ _ suffix _
  rw [Int.zero_add]
  exact ⟨valid.1, by simpa only [Int.add_zero] using suffix⟩

theorem appendValid : @string::append_text#d.lemma.1@ := by
  intro a b s ba bb valid
  intros
  exact utf8Concat a b ba bb valid.1 valid.2

run_cmd do
  checkNativeProofAxioms ``appendSize
  checkNativeProofAxioms ``rightSource
  checkNativeProofAxioms ``rightDestination
  checkNativeProofAxioms ``rightRead
  checkNativeProofAxioms ``rightSpace
  checkNativeProofAxioms ``rightCopy
  checkNativeProofAxioms ``rightStart
  checkNativeProofAxioms ``rightSpans
  checkNativeProofAxioms ``leftSource
  checkNativeProofAxioms ``leftDestination
  checkNativeProofAxioms ``leftRead
  checkNativeProofAxioms ``leftSpace
  checkNativeProofAxioms ``leftCopy
  checkNativeProofAxioms ``leftStart
  checkNativeProofAxioms ``leftSpans
  checkNativeProofAxioms ``appendValid

end NativeProof.TextTransfer
