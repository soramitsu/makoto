-- Work from the real scalar decoder and the span step in TextContracts.
-- The destination need only match the bytes in this scalar. Bytes before
-- or after the selected windows may differ, as may the two slice lengths.
namespace NativeProof.TextWidths
open Makoto.Seq MakotoPkg.m_string NativeProof.TextContracts

private theorem widthInWindow (s t : List Int) (i j w : Int)
    (positive : 0 < w) (lo : 0 ≤ i) (src : i + w ≤ len s)
    (start : 0 ≤ j) (dst : j + w ≤ len t)
    (same : ∀ k : Int, 0 ≤ k → k < w → get s (i + k) = get t (j + k))
    (width : sf_scalar_width s i = w) : sf_scalar_width t j = w := by
  have lead : get t j = get s i := by simpa using (same 0 (by decide) positive).symm
  unfold sf_scalar_width at width ⊢
  rw [if_neg (by omega)] at width
  rw [if_neg (by omega), lead]
  split at width
  · rw [if_pos (by assumption)]
    exact width
  rw [if_neg (by assumption)]
  split at width
  · rw [if_pos (by assumption)]
    split at width
    · rename_i good
      rw [← same 1 (by decide) (by omega), if_pos ⟨by omega, good.2⟩]
      exact width
    · omega
  rw [if_neg (by assumption)]
  split at width
  · rw [if_pos (by assumption)]
    split at width
    · rename_i good
      rw [← same 1 (by decide) (by omega), ← same 2 (by decide) (by omega)]
      rw [if_pos ⟨⟨⟨⟨by omega, good.1.1.1.2⟩, good.1.1.2⟩, good.1.2⟩, good.2⟩]
      exact width
    · omega
  rw [if_neg (by assumption)]
  split at width
  · rw [if_pos (by assumption)]
    split at width
    · rename_i good
      rw [← same 1 (by decide) (by omega), ← same 2 (by decide) (by omega),
          ← same 3 (by decide) (by omega)]
      rw [if_pos ⟨⟨⟨⟨⟨by omega, good.1.1.1.1.2⟩, good.1.1.1.2⟩, good.1.1.2⟩,
                    good.1.2⟩, good.2⟩]
      exact width
    · omega
  · omega

theorem emptyDefined : @string::span_empty#d.spec_wf.1@ := by
  intro s _
  exact ⟨⟨len_nonneg s, Int.le_refl _⟩, Int.le_refl _⟩

theorem emptySpan : @string::span_empty#d.lemma.1@ := by
  exact atEnd

theorem spanDefined : @string::span_case#d.spec_wf.1@ := by
  intros
  omega

theorem spanCase : @string::span_case#d.lemma.1@ := by
  intro s i bytes bounds valid
  have step := (scanStep s i bytes bounds.1 bounds.2).mp valid
  exact ⟨step.1, step.2.1⟩

theorem prependTailDefined : @string::prepend#d.spec_wf.1@ := by
  intros
  omega

theorem prependHeadDefined : @string::prepend#d.spec_wf.2@ := by
  intros
  omega

theorem prependSpan : @string::prepend#d.lemma.1@ := by
  intro s i w bytes bounds tail width
  apply (scanStep s i bytes (by omega) (by omega)).mpr
  rw [width]
  exact ⟨by omega, by omega, by omega, tail⟩

-- One byte
theorem start1Defined : @string::advance_1#d.spec_wf.1@ := by
  intros
  omega

theorem advance1Fits : @string::advance_1#d.lemma.1@ := by
  intro s i bytes bounds valid
  have fits := ((scanStep s i bytes bounds.1 bounds.2).mp valid.1).2.2.1
  rwa [valid.2] at fits

theorem tail1Defined : @string::advance_1#d.spec_wf.2@ := by
  intros
  omega

theorem advance1Span : @string::advance_1#d.lemma.2@ := by
  intro s i bytes bounds valid
  have tail := ((scanStep s i bytes bounds.1 bounds.2).mp valid.1).2.2.2
  rwa [valid.2] at tail

theorem width1Source0 : @string::width_1#d.spec_wf.1@ := by
  intros
  omega

theorem width1Target0 : @string::width_1#d.spec_wf.2@ := by
  intros
  omega

theorem width1 : @string::width_1#d.lemma.1@ := by
  intro s t i j _ _ bounds bytes width
  refine widthInWindow s t i j 1 (by decide) (by omega) (by omega) (by omega) (by omega) ?_ width
  intro k lo hi
  rw [show k = 0 by omega, Int.add_zero, Int.add_zero]
  exact bytes

-- Two bytes
theorem start2Defined : @string::advance_2#d.spec_wf.1@ := by
  intros
  omega

theorem advance2Fits : @string::advance_2#d.lemma.1@ := by
  intro s i bytes bounds valid
  have fits := ((scanStep s i bytes bounds.1 bounds.2).mp valid.1).2.2.1
  rwa [valid.2] at fits

theorem tail2Defined : @string::advance_2#d.spec_wf.2@ := by
  intros
  omega

theorem advance2Span : @string::advance_2#d.lemma.2@ := by
  intro s i bytes bounds valid
  have tail := ((scanStep s i bytes bounds.1 bounds.2).mp valid.1).2.2.2
  rwa [valid.2] at tail

theorem width2Source0 : @string::width_2#d.spec_wf.1@ := by
  intros
  omega

theorem width2Target0 : @string::width_2#d.spec_wf.2@ := by
  intros
  omega

theorem width2Source1 : @string::width_2#d.spec_wf.3@ := by
  intros
  omega

theorem width2Target1 : @string::width_2#d.spec_wf.4@ := by
  intros
  omega

theorem width2 : @string::width_2#d.lemma.1@ := by
  intro s t i j _ _ bounds bytes width
  refine widthInWindow s t i j 2 (by decide) (by omega) (by omega) (by omega) (by omega) ?_ width
  intro k lo hi
  have offsets : k = 0 ∨ k = 1 := by omega
  rcases offsets with rfl | rfl
  · simpa using bytes.1
  · exact bytes.2

-- Three bytes
theorem start3Defined : @string::advance_3#d.spec_wf.1@ := by
  intros
  omega

theorem advance3Fits : @string::advance_3#d.lemma.1@ := by
  intro s i bytes bounds valid
  have fits := ((scanStep s i bytes bounds.1 bounds.2).mp valid.1).2.2.1
  rwa [valid.2] at fits

theorem tail3Defined : @string::advance_3#d.spec_wf.2@ := by
  intros
  omega

theorem advance3Span : @string::advance_3#d.lemma.2@ := by
  intro s i bytes bounds valid
  have tail := ((scanStep s i bytes bounds.1 bounds.2).mp valid.1).2.2.2
  rwa [valid.2] at tail

theorem width3Source0 : @string::width_3#d.spec_wf.1@ := by
  intros
  omega

theorem width3Target0 : @string::width_3#d.spec_wf.2@ := by
  intros
  omega

theorem width3Source1 : @string::width_3#d.spec_wf.3@ := by
  intros
  omega

theorem width3Target1 : @string::width_3#d.spec_wf.4@ := by
  intros
  omega

theorem width3Source2 : @string::width_3#d.spec_wf.5@ := by
  intros
  omega

theorem width3Target2 : @string::width_3#d.spec_wf.6@ := by
  intros
  omega

theorem width3 : @string::width_3#d.lemma.1@ := by
  intro s t i j _ _ bounds bytes width
  refine widthInWindow s t i j 3 (by decide) (by omega) (by omega) (by omega) (by omega) ?_ width
  intro k lo hi
  have offsets : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases offsets with rfl | rfl | rfl
  · simpa using bytes.1.1
  · exact bytes.1.2
  · exact bytes.2

-- Four bytes
theorem start4Defined : @string::advance_4#d.spec_wf.1@ := by
  intros
  omega

theorem advance4Fits : @string::advance_4#d.lemma.1@ := by
  intro s i bytes bounds valid
  have fits := ((scanStep s i bytes bounds.1 bounds.2).mp valid.1).2.2.1
  rwa [valid.2] at fits

theorem tail4Defined : @string::advance_4#d.spec_wf.2@ := by
  intros
  omega

theorem advance4Span : @string::advance_4#d.lemma.2@ := by
  intro s i bytes bounds valid
  have tail := ((scanStep s i bytes bounds.1 bounds.2).mp valid.1).2.2.2
  rwa [valid.2] at tail

theorem width4Source0 : @string::width_4#d.spec_wf.1@ := by
  intros
  omega

theorem width4Target0 : @string::width_4#d.spec_wf.2@ := by
  intros
  omega

theorem width4Source1 : @string::width_4#d.spec_wf.3@ := by
  intros
  omega

theorem width4Target1 : @string::width_4#d.spec_wf.4@ := by
  intros
  omega

theorem width4Source2 : @string::width_4#d.spec_wf.5@ := by
  intros
  omega

theorem width4Target2 : @string::width_4#d.spec_wf.6@ := by
  intros
  omega

theorem width4Source3 : @string::width_4#d.spec_wf.7@ := by
  intros
  omega

theorem width4Target3 : @string::width_4#d.spec_wf.8@ := by
  intros
  omega

theorem width4 : @string::width_4#d.lemma.1@ := by
  intro s t i j _ _ bounds bytes width
  refine widthInWindow s t i j 4 (by decide) (by omega) (by omega) (by omega) (by omega) ?_ width
  intro k lo hi
  have offsets : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases offsets with rfl | rfl | rfl | rfl
  · simpa using bytes.1.1.1
  · exact bytes.1.1.2
  · exact bytes.1.2
  · exact bytes.2

-- Each pair has the same length and agrees before its last byte.
-- Replacing just that byte turns a complete scalar into an invalid one.
theorem lastByteOne : sf_scalar_width [0] 0 = 1 ∧ sf_scalar_width [128] 0 = 0 := by
  simp [sf_scalar_width, Makoto.Seq.get, Makoto.Seq.len, List.getD]

theorem lastByteTwo :
    sf_scalar_width [194, 128] 0 = 2 ∧ sf_scalar_width [194, 127] 0 = 0 := by
  simp [sf_scalar_width, sf_cont, Makoto.Seq.get, Makoto.Seq.len, List.getD]

theorem lastByteThree :
    sf_scalar_width [224, 160, 128] 0 = 3 ∧ sf_scalar_width [224, 160, 127] 0 = 0 := by
  simp [sf_scalar_width, sf_cont, Makoto.Seq.get, Makoto.Seq.len, List.getD]

theorem lastByteFour :
    sf_scalar_width [240, 144, 128, 128] 0 = 4 ∧ sf_scalar_width [240, 144, 128, 127] 0 = 0 := by
  simp [sf_scalar_width, sf_cont, Makoto.Seq.get, Makoto.Seq.len, List.getD]

run_cmd do
  checkNativeProofAxioms ``lastByteOne
  checkNativeProofAxioms ``lastByteTwo
  checkNativeProofAxioms ``lastByteThree
  checkNativeProofAxioms ``lastByteFour
  checkNativeProofAxioms ``widthInWindow
  checkNativeProofAxioms ``emptyDefined
  checkNativeProofAxioms ``emptySpan
  checkNativeProofAxioms ``spanDefined
  checkNativeProofAxioms ``spanCase
  checkNativeProofAxioms ``prependTailDefined
  checkNativeProofAxioms ``prependHeadDefined
  checkNativeProofAxioms ``prependSpan
  checkNativeProofAxioms ``start1Defined
  checkNativeProofAxioms ``advance1Fits
  checkNativeProofAxioms ``tail1Defined
  checkNativeProofAxioms ``advance1Span
  checkNativeProofAxioms ``width1Source0
  checkNativeProofAxioms ``width1Target0
  checkNativeProofAxioms ``width1
  checkNativeProofAxioms ``start2Defined
  checkNativeProofAxioms ``advance2Fits
  checkNativeProofAxioms ``tail2Defined
  checkNativeProofAxioms ``advance2Span
  checkNativeProofAxioms ``width2Source0
  checkNativeProofAxioms ``width2Target0
  checkNativeProofAxioms ``width2Source1
  checkNativeProofAxioms ``width2Target1
  checkNativeProofAxioms ``width2
  checkNativeProofAxioms ``start3Defined
  checkNativeProofAxioms ``advance3Fits
  checkNativeProofAxioms ``tail3Defined
  checkNativeProofAxioms ``advance3Span
  checkNativeProofAxioms ``width3Source0
  checkNativeProofAxioms ``width3Target0
  checkNativeProofAxioms ``width3Source1
  checkNativeProofAxioms ``width3Target1
  checkNativeProofAxioms ``width3Source2
  checkNativeProofAxioms ``width3Target2
  checkNativeProofAxioms ``width3
  checkNativeProofAxioms ``start4Defined
  checkNativeProofAxioms ``advance4Fits
  checkNativeProofAxioms ``tail4Defined
  checkNativeProofAxioms ``advance4Span
  checkNativeProofAxioms ``width4Source0
  checkNativeProofAxioms ``width4Target0
  checkNativeProofAxioms ``width4Source1
  checkNativeProofAxioms ``width4Target1
  checkNativeProofAxioms ``width4Source2
  checkNativeProofAxioms ``width4Target2
  checkNativeProofAxioms ``width4Source3
  checkNativeProofAxioms ``width4Target3
  checkNativeProofAxioms ``width4

end NativeProof.TextWidths
