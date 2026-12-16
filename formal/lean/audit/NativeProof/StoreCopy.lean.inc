-- Prove the complete copy loop on the emitted byte slice. The guard and
-- the increment use the loop index, whereas the load uses its saved value.
namespace NativeProof.StoreCopy
open Makoto.Seq

private theorem loopBody {i limit : Int} {test : Bool}
    (guardEq : test = decide (i < limit)) (entered : test = true) : i < limit :=
  of_decide_eq_true (guardEq.symm.trans entered)

-- unwrap_spec reaches its empty fallback only under inconsistent tags.
theorem resultDefined : @kvstore::copy_bytes#d.spec_wf.1@ := by
  intro _ _ _ _ ok err
  omega

theorem emptyDefined : @kvstore::copy_bytes#s2.spec_wf.1@ := by
  intros
  exact ⟨Int.le_refl _, Int.le_refl _, len_nonneg _⟩

theorem emptyPrefix : @kvstore::copy_bytes#s2.assert.1@ := by
  intros
  simp [subrange]

theorem entryBounds : @kvstore::copy_bytes#s7.invariant_entry.1@ := by
  intros
  omega

theorem entryDefined : @kvstore::copy_bytes#s7.spec_wf.1@ := by
  intros
  omega

theorem entryPrefix : @kvstore::copy_bytes#s7.invariant_entry.2@ := by
  iterate 10 intro
  intro empty _ read stored _ initial zero
  iterate 5 intro
  intro start _ _
  rw [stored, read, empty, start, zero, initial]

theorem headDefined : @kvstore::copy_bytes#s7.spec_wf.2@ := by
  intros
  omega

theorem incrementFits : @kvstore::copy_bytes#s10.overflow.1@ := by
  iterate 32 intro
  intro guardEq taken _ _
  have entered := loopBody guardEq taken
  omega

theorem prefixDefined : @kvstore::copy_bytes#s12.spec_wf.1@ := by
  intros
  omega

theorem nextDefined : @kvstore::copy_bytes#s13.spec_wf.1@ := by
  iterate 35 intro
  intro guardEq taken
  have entered := loopBody guardEq taken
  intros
  omega

theorem prefixLength : @kvstore::copy_bytes#s14.assert.1@ := by
  iterate 44 intro
  intro before _ _ _
  rw [before, len_subrange _ (by omega) (by omega) (by omega), Int.sub_zero]

theorem nextLength : @kvstore::copy_bytes#s15.assert.1@ := by
  iterate 36 intro
  intro guardEq taken
  have entered := loopBody guardEq taken
  iterate 8 intro
  intro after _ _
  rw [after, len_subrange _ (by omega) (by omega) (by omega), Int.sub_zero]

theorem appendDefined : @kvstore::copy_bytes#s16.spec_wf.1@ := by
  iterate 36 intro
  intro guardEq taken
  have entered := loopBody guardEq taken
  intros
  omega

theorem appendLength : @kvstore::copy_bytes#s16.precondition.1@ := by
  iterate 48 intro
  intro before after
  rw [len_push, before, after]

-- The appended cell is the byte at the saved index. Every earlier cell
-- is read at the same offset in both subranges.
theorem appendCells : @kvstore::copy_bytes#s16.precondition.2@ := by
  iterate 11 intro
  intro i _ _ prior _
  iterate 28 intro
  intro before _ after _ priorLen nextLen k bounds
  rw [after, get_subrange _ (Int.le_refl _) bounds.1 (by omega), Int.zero_add]
  by_cases earlier : k < len prior
  · rw [get_push_prefix _ _ earlier, before,
        get_subrange _ (Int.le_refl _) bounds.1 (by omega), Int.zero_add]
  · have last : k = i := by omega
    rw [last, ← priorLen, get_push_last]

theorem loadBounds : @kvstore::copy_bytes#s17.bounds.1@ := by
  iterate 36 intro
  intro guardEq taken
  have entered := loopBody guardEq taken
  intros
  omega

theorem allocationFailure : @kvstore::copy_bytes#s24.postcondition.1@ := by
  iterate 73 intro
  intro result _ ok
  rw [result] at ok
  exact ((by decide : (1 : Int) ≠ 0) ok).elim

theorem preservedBounds : @kvstore::copy_bytes#s7.invariant_preserved.1@ := by
  iterate 44 intro
  intro guardEq taken
  have entered := loopBody guardEq taken
  intros
  omega

theorem preservedDefined : @kvstore::copy_bytes#s7.spec_wf.3@ := by
  intros
  omega

theorem preservedPrefix : @kvstore::copy_bytes#s7.invariant_preserved.2@ := by
  iterate 43 intro
  intro previous _ _ saved _ increment _ index _
  intro before _ after _ _ _ appended offset _ _ byte _ _
  intro pushOk _ stored read tmp ok _ _
  rw [tmp, read] at ok
  rw [before, after, saved] at appended
  rw [stored, pushOk ok, previous, index, increment, byte, offset, saved]
  exact appended.symm

theorem termination : @kvstore::copy_bytes#s7.termination.1@ := by
  intros
  omega

theorem fullDefined : @kvstore::copy_bytes#s25.spec_wf.1@ := by
  intros
  exact ⟨Int.le_refl _, len_nonneg _, Int.le_refl _⟩

theorem fullSlice : @kvstore::copy_bytes#s25.assert.1@ := by
  intros
  simp [subrange, len]

theorem exitPrefix : @kvstore::copy_bytes#s26.assert.1@ := by
  intro bytes _ _ _ _ _ _ _ _ i _
  iterate 19 intro
  intro contents guardEq stopped full
  have exit := of_decide_eq_false (guardEq.symm.trans stopped)
  have done : i = len bytes := by omega
  rw [contents, done, full]

theorem copySuccess : @kvstore::copy_bytes#s28.postcondition.1@ := by
  iterate 35 intro
  intro contents result _ ok
  rw [if_pos ok, result]
  exact contents

run_cmd do
  checkNativeProofAxioms ``resultDefined
  checkNativeProofAxioms ``emptyDefined
  checkNativeProofAxioms ``emptyPrefix
  checkNativeProofAxioms ``entryBounds
  checkNativeProofAxioms ``entryDefined
  checkNativeProofAxioms ``entryPrefix
  checkNativeProofAxioms ``headDefined
  checkNativeProofAxioms ``incrementFits
  checkNativeProofAxioms ``prefixDefined
  checkNativeProofAxioms ``nextDefined
  checkNativeProofAxioms ``prefixLength
  checkNativeProofAxioms ``nextLength
  checkNativeProofAxioms ``appendDefined
  checkNativeProofAxioms ``appendLength
  checkNativeProofAxioms ``appendCells
  checkNativeProofAxioms ``loadBounds
  checkNativeProofAxioms ``allocationFailure
  checkNativeProofAxioms ``preservedBounds
  checkNativeProofAxioms ``preservedDefined
  checkNativeProofAxioms ``preservedPrefix
  checkNativeProofAxioms ``termination
  checkNativeProofAxioms ``fullDefined
  checkNativeProofAxioms ``fullSlice
  checkNativeProofAxioms ``exitPrefix
  checkNativeProofAxioms ``copySuccess

end NativeProof.StoreCopy
