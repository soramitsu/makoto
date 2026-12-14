-- Check the original definition goals for the string representation
-- and the byte reads and recursive calls of the UTF-8 validator.
namespace NativeProof.TextDefinitions
open Makoto.Seq

theorem bytesRange : @string::bytes#d.refinement.1@ := by
  intro _ storage
  exact storage.2.2

theorem fromBytesStorage : @string::from_bytes#d.refinement.1@ := by
  intro _ storage _
  exact storage

-- Every read of a leading byte is guarded by the first range test.
-- Subsequent reads use the last index checked by the short-circuit
-- condition for that width. Earlier continuation tests are irrelevant.
private theorem leading {i n : Int} (inside : ¬ (i < 0 ∨ i ≥ n)) :
    0 ≤ i ∧ i < n := by
  omega

private theorem continuation {i n last offset : Int} (inside : ¬ (i < 0 ∨ i ≥ n))
    (room : i + last < n) (lo : 0 ≤ offset) (hi : offset ≤ last) :
    0 ≤ i + offset ∧ i + offset < n := by
  omega

theorem asciiLead : @string::scalar_width#d.spec_wf.1@ := by
  intro _ _ _ inside
  exact leading inside

theorem twoLower : @string::scalar_width#d.spec_wf.2@ := by
  intro _ _ _ inside _
  exact leading inside

theorem twoUpper : @string::scalar_width#d.spec_wf.3@ := by
  intro _ _ _ inside _ _
  exact leading inside

theorem twoNext : @string::scalar_width#d.spec_wf.4@ := by
  intro _ _ _ inside _ _ guard
  exact continuation inside guard (by decide) (by decide)

theorem threeLower : @string::scalar_width#d.spec_wf.5@ := by
  intro _ _ _ inside _ _
  exact leading inside

theorem threeUpper : @string::scalar_width#d.spec_wf.6@ := by
  intro _ _ _ inside _ _ _
  exact leading inside

theorem threeNext : @string::scalar_width#d.spec_wf.7@ := by
  intro _ _ _ inside _ _ _ guard
  exact continuation inside guard (by decide) (by decide)

theorem threeLast : @string::scalar_width#d.spec_wf.8@ := by
  intro _ _ _ inside _ _ _ guard
  exact continuation inside guard.1 (by decide) (by decide)

theorem threeE0Lead : @string::scalar_width#d.spec_wf.9@ := by
  intro _ _ _ inside _ _ _ _
  exact leading inside

theorem threeE0Next : @string::scalar_width#d.spec_wf.10@ := by
  intro _ _ _ inside _ _ _ guard _
  exact continuation inside guard.1.1 (by decide) (by decide)

theorem threeEDLead : @string::scalar_width#d.spec_wf.11@ := by
  intro _ _ _ inside _ _ _ _
  exact leading inside

theorem threeEDNext : @string::scalar_width#d.spec_wf.12@ := by
  intro _ _ _ inside _ _ _ guard _
  exact continuation inside guard.1.1.1 (by decide) (by decide)

theorem fourLower : @string::scalar_width#d.spec_wf.13@ := by
  intro _ _ _ inside _ _ _
  exact leading inside

theorem fourUpper : @string::scalar_width#d.spec_wf.14@ := by
  intro _ _ _ inside _ _ _ _
  exact leading inside

theorem fourNext : @string::scalar_width#d.spec_wf.15@ := by
  intro _ _ _ inside _ _ _ _ guard
  exact continuation inside guard (by decide) (by decide)

theorem fourMiddle : @string::scalar_width#d.spec_wf.16@ := by
  intro _ _ _ inside _ _ _ _ guard
  exact continuation inside guard.1 (by decide) (by decide)

theorem fourLast : @string::scalar_width#d.spec_wf.17@ := by
  intro _ _ _ inside _ _ _ _ guard
  exact continuation inside guard.1.1 (by decide) (by decide)

theorem fourF0Lead : @string::scalar_width#d.spec_wf.18@ := by
  intro _ _ _ inside _ _ _ _ _
  exact leading inside

theorem fourF0Next : @string::scalar_width#d.spec_wf.19@ := by
  intro _ _ _ inside _ _ _ _ guard _
  exact continuation inside guard.1.1.1 (by decide) (by decide)

theorem fourF4Lead : @string::scalar_width#d.spec_wf.20@ := by
  intro _ _ _ inside _ _ _ _ _
  exact leading inside

theorem fourF4Next : @string::scalar_width#d.spec_wf.21@ := by
  intro _ _ _ inside _ _ _ _ guard _
  exact continuation inside guard.1.1.1.1 (by decide) (by decide)

-- A single byte advances because the cursor has not reached the end.
-- Longer steps have an explicit end bound. In each case the number
-- of remaining bytes is nonnegative and decreases strictly.
theorem spanDomain1 : @string::utf8_span#d.spec_wf.1@ := by
  intro _ _ _ _ range different _
  omega

theorem spanDecrease1 : @string::utf8_span#d.termination.1@ := by
  intros
  omega

theorem spanDomain2 : @string::utf8_span#d.spec_wf.2@ := by
  intro _ _ _ _ range _ _ step
  exact ⟨⟨by omega, step.2⟩, range.2⟩

theorem spanDecrease2 : @string::utf8_span#d.termination.2@ := by
  intros
  omega

theorem spanDomain3 : @string::utf8_span#d.spec_wf.3@ := by
  intro _ _ _ _ range _ _ _ step
  exact ⟨⟨by omega, step.2⟩, range.2⟩

theorem spanDecrease3 : @string::utf8_span#d.termination.3@ := by
  intros
  omega

theorem spanDomain4 : @string::utf8_span#d.spec_wf.4@ := by
  intro _ _ _ _ range _ _ _ _ step
  exact ⟨⟨by omega, step.2⟩, range.2⟩

theorem spanDecrease4 : @string::utf8_span#d.termination.4@ := by
  intros
  omega

theorem fullSpan : @string::utf8#d.spec_wf.1@ := by
  intro s _
  exact ⟨⟨Int.le_refl _, len_nonneg s⟩, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``bytesRange
  checkNativeProofAxioms ``fromBytesStorage
  checkNativeProofAxioms ``leading
  checkNativeProofAxioms ``continuation
  checkNativeProofAxioms ``asciiLead
  checkNativeProofAxioms ``twoLower
  checkNativeProofAxioms ``twoUpper
  checkNativeProofAxioms ``twoNext
  checkNativeProofAxioms ``threeLower
  checkNativeProofAxioms ``threeUpper
  checkNativeProofAxioms ``threeNext
  checkNativeProofAxioms ``threeLast
  checkNativeProofAxioms ``threeE0Lead
  checkNativeProofAxioms ``threeE0Next
  checkNativeProofAxioms ``threeEDLead
  checkNativeProofAxioms ``threeEDNext
  checkNativeProofAxioms ``fourLower
  checkNativeProofAxioms ``fourUpper
  checkNativeProofAxioms ``fourNext
  checkNativeProofAxioms ``fourMiddle
  checkNativeProofAxioms ``fourLast
  checkNativeProofAxioms ``fourF0Lead
  checkNativeProofAxioms ``fourF0Next
  checkNativeProofAxioms ``fourF4Lead
  checkNativeProofAxioms ``fourF4Next
  checkNativeProofAxioms ``spanDomain1
  checkNativeProofAxioms ``spanDecrease1
  checkNativeProofAxioms ``spanDomain2
  checkNativeProofAxioms ``spanDecrease2
  checkNativeProofAxioms ``spanDomain3
  checkNativeProofAxioms ``spanDecrease3
  checkNativeProofAxioms ``spanDomain4
  checkNativeProofAxioms ``spanDecrease4
  checkNativeProofAxioms ``fullSpan

end NativeProof.TextDefinitions
