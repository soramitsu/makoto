-- Reservation can change a chain's capacity. Its elements stay fixed
-- until vec_push, and the granted slot must cover one more entry.
namespace NativeProof.CollectionAppend
open Makoto.Seq Makoto.V2

theorem noRoomNotOk : @collections::append_entry#s7.postcondition.1@ := by
  iterate 22 intro
  intro result ok
  rw [result] at ok
  exact ((by decide : (1 : Int) ≠ 0) ok).elim

theorem noRoomContents : @collections::append_entry#s7.postcondition.2@ := by
  iterate 13 intro
  intro kept _ _ stored
  intros
  rw [stored, kept]

theorem pushCapacity : @collections::append_entry#s8.precondition.1@ := by
  iterate 11 intro
  intro kept reserve _ stored read room test passed
  simp [test, room, read] at passed
  have fits := reserve passed
  rw [stored, kept]
  exact fits

theorem pushedContents : @collections::append_entry#s10.postcondition.1@ := by
  iterate 14 intro
  intro kept _ _ reserved
  iterate 5 intro
  intro pushed _ stored _ _
  rw [stored, pushed, reserved, kept]

theorem pushedNotErr : @collections::append_entry#s10.postcondition.2@ := by
  iterate 26 intro
  intro result failed
  rw [result] at failed
  exact ((by decide : (0 : Int) ≠ 1) failed).elim

-- All reads in the selected-chain contract refer to the same four-cell
-- snapshot. An update preserves its length, including on failure.
theorem inputCell : @collections::append_selected#d.spec_wf.1@ := by
  iterate 7 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem writtenIndex : @collections::append_selected#d.spec_wf.2@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem writtenCell : @collections::append_selected#d.spec_wf.3@ := by
  iterate 9 intro
  intro shape
  intros
  rw [len_update, shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem otherUpdate0 : @collections::append_selected#d.spec_wf.4@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem otherReplaced0 : @collections::append_selected#d.spec_wf.5@ := by
  iterate 9 intro
  intro shape
  intros
  rw [len_update, shape.1.1]
  decide

theorem otherOriginal0 : @collections::append_selected#d.spec_wf.6@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem otherUpdate1 : @collections::append_selected#d.spec_wf.7@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem otherReplaced1 : @collections::append_selected#d.spec_wf.8@ := by
  iterate 9 intro
  intro shape
  intros
  rw [len_update, shape.1.1]
  decide

theorem otherOriginal1 : @collections::append_selected#d.spec_wf.9@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem otherUpdate2 : @collections::append_selected#d.spec_wf.10@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem otherReplaced2 : @collections::append_selected#d.spec_wf.11@ := by
  iterate 9 intro
  intro shape
  intros
  rw [len_update, shape.1.1]
  decide

theorem otherOriginal2 : @collections::append_selected#d.spec_wf.12@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem otherUpdate3 : @collections::append_selected#d.spec_wf.13@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem otherReplaced3 : @collections::append_selected#d.spec_wf.14@ := by
  iterate 9 intro
  intro shape
  intros
  rw [len_update, shape.1.1]
  decide

theorem otherOriginal3 : @collections::append_selected#d.spec_wf.15@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem failedUpdate0 : @collections::append_selected#d.spec_wf.16@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem failedReplaced0 : @collections::append_selected#d.spec_wf.17@ := by
  iterate 9 intro
  intro shape
  intros
  rw [len_update, shape.1.1]
  decide

theorem failedOriginal0 : @collections::append_selected#d.spec_wf.18@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem failedUpdate1 : @collections::append_selected#d.spec_wf.19@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem failedReplaced1 : @collections::append_selected#d.spec_wf.20@ := by
  iterate 9 intro
  intro shape
  intros
  rw [len_update, shape.1.1]
  decide

theorem failedOriginal1 : @collections::append_selected#d.spec_wf.21@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem failedUpdate2 : @collections::append_selected#d.spec_wf.22@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem failedReplaced2 : @collections::append_selected#d.spec_wf.23@ := by
  iterate 9 intro
  intro shape
  intros
  rw [len_update, shape.1.1]
  decide

theorem failedOriginal2 : @collections::append_selected#d.spec_wf.24@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem failedUpdate3 : @collections::append_selected#d.spec_wf.25@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem failedReplaced3 : @collections::append_selected#d.spec_wf.26@ := by
  iterate 9 intro
  intro shape
  intros
  rw [len_update, shape.1.1]
  decide

theorem failedOriginal3 : @collections::append_selected#d.spec_wf.27@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

-- Establish each lemma's preconditions at its own call site.
theorem untouchedIndex0 : @collections::append_selected#s2.precondition.1@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem untouchedCell0 : @collections::append_selected#s2.precondition.2@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem untouchedIndex1 : @collections::append_selected#s3.precondition.1@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem untouchedCell1 : @collections::append_selected#s3.precondition.2@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem untouchedIndex2 : @collections::append_selected#s4.precondition.1@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem untouchedCell2 : @collections::append_selected#s4.precondition.2@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem untouchedIndex3 : @collections::append_selected#s5.precondition.1@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem untouchedCell3 : @collections::append_selected#s5.precondition.2@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem failedSelected : @collections::append_selected#s7.precondition.1@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem equalIndex0 : @collections::append_selected#s8.precondition.1@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem equalCell0 : @collections::append_selected#s8.precondition.2@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem equalElements0 : @collections::append_selected#s8.precondition.3@ := by
  iterate 13 intro
  intro before _ _ unchanged stored read alias
  iterate 4 intro
  intro failed
  intros
  rw [alias, read] at failed
  rw [stored, unchanged failed, before]

theorem equalIndex1 : @collections::append_selected#s9.precondition.1@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem equalCell1 : @collections::append_selected#s9.precondition.2@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem equalElements1 : @collections::append_selected#s9.precondition.3@ := by
  iterate 13 intro
  intro before _ _ unchanged stored read alias
  iterate 4 intro
  intro failed
  intros
  rw [alias, read] at failed
  rw [stored, unchanged failed, before]

theorem equalIndex2 : @collections::append_selected#s10.precondition.1@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem equalCell2 : @collections::append_selected#s10.precondition.2@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem equalElements2 : @collections::append_selected#s10.precondition.3@ := by
  iterate 13 intro
  intro before _ _ unchanged stored read alias
  iterate 4 intro
  intro failed
  intros
  rw [alias, read] at failed
  rw [stored, unchanged failed, before]

theorem equalIndex3 : @collections::append_selected#s11.precondition.1@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem equalCell3 : @collections::append_selected#s11.precondition.2@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem equalElements3 : @collections::append_selected#s11.precondition.3@ := by
  iterate 13 intro
  intro before _ _ unchanged stored read alias
  iterate 4 intro
  intro failed
  intros
  rw [alias, read] at failed
  rw [stored, unchanged failed, before]

theorem successSelected : @collections::append_selected#s13.precondition.1@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

-- Re-derive the postconditions from the append_entry call and the
-- sequence laws, independently of the intervening cell lemmas.
private theorem keptCell {α : Type} [Inhabited α] (xs : List (Vec α))
    (i j : Int) (v : Vec α) (lo : 0 ≤ i) (hi : i < len xs)
    (same : v.elems = (get xs i).elems) :
    (get (update xs i v) j).elems = (get xs j).elems := by
  by_cases h : i = j
  · rw [← h, get_update_hit _ _ lo hi, same]
  · rw [get_update_miss _ _ h]

theorem failurePush : @collections::append_selected#s12.postcondition.1@ := by
  iterate 30 intro
  intro impossible
  contradiction

theorem failureWrite : @collections::append_selected#s12.postcondition.2@ := by
  iterate 12 intro
  intro shape
  intros
  exact get_update_hit _ _ shape.1.2 (by rw [shape.1.1]; exact shape.2)

theorem failureOther0 : @collections::append_selected#s12.postcondition.3@ := by
  iterate 30 intro
  intro different
  rw [get_update_miss _ _ different]

theorem failureOther1 : @collections::append_selected#s12.postcondition.4@ := by
  iterate 30 intro
  intro different
  rw [get_update_miss _ _ different]

theorem failureOther2 : @collections::append_selected#s12.postcondition.5@ := by
  iterate 30 intro
  intro different
  rw [get_update_miss _ _ different]

theorem failureOther3 : @collections::append_selected#s12.postcondition.6@ := by
  iterate 30 intro
  intro different
  rw [get_update_miss _ _ different]

theorem failurePreserved : @collections::append_selected#s12.postcondition.7@ := by
  iterate 16 intro
  intro unchanged stored read alias
  iterate 4 intro
  intro failed
  intros
  rw [alias, read] at failed
  rw [stored, unchanged failed]

theorem failureCell0 : @collections::append_selected#s12.postcondition.8@ := by
  iterate 12 intro
  intro shape before _ _ unchanged stored read alias
  iterate 4 intro
  intro failed
  intros
  rw [alias, read] at failed
  apply keptCell _ _ _ _ shape.1.2 (by rw [shape.1.1]; exact shape.2)
  rw [stored, unchanged failed, before]

theorem failureCell1 : @collections::append_selected#s12.postcondition.9@ := by
  iterate 12 intro
  intro shape before _ _ unchanged stored read alias
  iterate 4 intro
  intro failed
  intros
  rw [alias, read] at failed
  apply keptCell _ _ _ _ shape.1.2 (by rw [shape.1.1]; exact shape.2)
  rw [stored, unchanged failed, before]

theorem failureCell2 : @collections::append_selected#s12.postcondition.10@ := by
  iterate 12 intro
  intro shape before _ _ unchanged stored read alias
  iterate 4 intro
  intro failed
  intros
  rw [alias, read] at failed
  apply keptCell _ _ _ _ shape.1.2 (by rw [shape.1.1]; exact shape.2)
  rw [stored, unchanged failed, before]

theorem failureCell3 : @collections::append_selected#s12.postcondition.11@ := by
  iterate 12 intro
  intro shape before _ _ unchanged stored read alias
  iterate 4 intro
  intro failed
  intros
  rw [alias, read] at failed
  apply keptCell _ _ _ _ shape.1.2 (by rw [shape.1.1]; exact shape.2)
  rw [stored, unchanged failed, before]

theorem successPush : @collections::append_selected#s14.postcondition.1@ := by
  iterate 15 intro
  intro pushed _ stored read alias
  iterate 4 intro
  intro ok _ _
  rw [alias, read] at ok
  rw [stored, pushed ok]

theorem successWrite : @collections::append_selected#s14.postcondition.2@ := by
  iterate 12 intro
  intro shape
  intros
  exact get_update_hit _ _ shape.1.2 (by rw [shape.1.1]; exact shape.2)

theorem successOther0 : @collections::append_selected#s14.postcondition.3@ := by
  iterate 26 intro
  intro different
  rw [get_update_miss _ _ different]

theorem successOther1 : @collections::append_selected#s14.postcondition.4@ := by
  iterate 26 intro
  intro different
  rw [get_update_miss _ _ different]

theorem successOther2 : @collections::append_selected#s14.postcondition.5@ := by
  iterate 26 intro
  intro different
  rw [get_update_miss _ _ different]

theorem successOther3 : @collections::append_selected#s14.postcondition.6@ := by
  iterate 26 intro
  intro different
  rw [get_update_miss _ _ different]

theorem successPreserved : @collections::append_selected#s14.postcondition.7@ := by
  iterate 26 intro
  intro impossible
  exact (impossible rfl).elim

theorem successCell0 : @collections::append_selected#s14.postcondition.8@ := by
  iterate 26 intro
  intro impossible
  exact (impossible rfl).elim

theorem successCell1 : @collections::append_selected#s14.postcondition.9@ := by
  iterate 26 intro
  intro impossible
  exact (impossible rfl).elim

theorem successCell2 : @collections::append_selected#s14.postcondition.10@ := by
  iterate 26 intro
  intro impossible
  exact (impossible rfl).elim

theorem successCell3 : @collections::append_selected#s14.postcondition.11@ := by
  iterate 26 intro
  intro impossible
  exact (impossible rfl).elim

run_cmd do
  checkNativeProofAxioms ``keptCell
  checkNativeProofAxioms ``noRoomNotOk
  checkNativeProofAxioms ``noRoomContents
  checkNativeProofAxioms ``pushCapacity
  checkNativeProofAxioms ``pushedContents
  checkNativeProofAxioms ``pushedNotErr
  checkNativeProofAxioms ``inputCell
  checkNativeProofAxioms ``writtenIndex
  checkNativeProofAxioms ``writtenCell
  checkNativeProofAxioms ``otherUpdate0
  checkNativeProofAxioms ``otherReplaced0
  checkNativeProofAxioms ``otherOriginal0
  checkNativeProofAxioms ``otherUpdate1
  checkNativeProofAxioms ``otherReplaced1
  checkNativeProofAxioms ``otherOriginal1
  checkNativeProofAxioms ``otherUpdate2
  checkNativeProofAxioms ``otherReplaced2
  checkNativeProofAxioms ``otherOriginal2
  checkNativeProofAxioms ``otherUpdate3
  checkNativeProofAxioms ``otherReplaced3
  checkNativeProofAxioms ``otherOriginal3
  checkNativeProofAxioms ``failedUpdate0
  checkNativeProofAxioms ``failedReplaced0
  checkNativeProofAxioms ``failedOriginal0
  checkNativeProofAxioms ``failedUpdate1
  checkNativeProofAxioms ``failedReplaced1
  checkNativeProofAxioms ``failedOriginal1
  checkNativeProofAxioms ``failedUpdate2
  checkNativeProofAxioms ``failedReplaced2
  checkNativeProofAxioms ``failedOriginal2
  checkNativeProofAxioms ``failedUpdate3
  checkNativeProofAxioms ``failedReplaced3
  checkNativeProofAxioms ``failedOriginal3
  checkNativeProofAxioms ``untouchedIndex0
  checkNativeProofAxioms ``untouchedCell0
  checkNativeProofAxioms ``untouchedIndex1
  checkNativeProofAxioms ``untouchedCell1
  checkNativeProofAxioms ``untouchedIndex2
  checkNativeProofAxioms ``untouchedCell2
  checkNativeProofAxioms ``untouchedIndex3
  checkNativeProofAxioms ``untouchedCell3
  checkNativeProofAxioms ``failedSelected
  checkNativeProofAxioms ``equalIndex0
  checkNativeProofAxioms ``equalCell0
  checkNativeProofAxioms ``equalElements0
  checkNativeProofAxioms ``equalIndex1
  checkNativeProofAxioms ``equalCell1
  checkNativeProofAxioms ``equalElements1
  checkNativeProofAxioms ``equalIndex2
  checkNativeProofAxioms ``equalCell2
  checkNativeProofAxioms ``equalElements2
  checkNativeProofAxioms ``equalIndex3
  checkNativeProofAxioms ``equalCell3
  checkNativeProofAxioms ``equalElements3
  checkNativeProofAxioms ``successSelected
  checkNativeProofAxioms ``failurePush
  checkNativeProofAxioms ``failureWrite
  checkNativeProofAxioms ``failureOther0
  checkNativeProofAxioms ``failureOther1
  checkNativeProofAxioms ``failureOther2
  checkNativeProofAxioms ``failureOther3
  checkNativeProofAxioms ``failurePreserved
  checkNativeProofAxioms ``failureCell0
  checkNativeProofAxioms ``failureCell1
  checkNativeProofAxioms ``failureCell2
  checkNativeProofAxioms ``failureCell3
  checkNativeProofAxioms ``successPush
  checkNativeProofAxioms ``successWrite
  checkNativeProofAxioms ``successOther0
  checkNativeProofAxioms ``successOther1
  checkNativeProofAxioms ``successOther2
  checkNativeProofAxioms ``successOther3
  checkNativeProofAxioms ``successPreserved
  checkNativeProofAxioms ``successCell0
  checkNativeProofAxioms ``successCell1
  checkNativeProofAxioms ``successCell2
  checkNativeProofAxioms ``successCell3

end NativeProof.CollectionAppend
