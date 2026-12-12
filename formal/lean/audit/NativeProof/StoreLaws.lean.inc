-- These are the original linked goals, with the byte-sequence keys and
-- owned entry carrier that occur in the table proofs. The conclusions
-- use only the map and sequence definitions and the stated hypotheses.
namespace NativeProof.StoreLaws
open Makoto.V2

theorem insertCommute : @collections::insert_commute#d.lemma.1@ := by
  intro m k v x y _ _ _ _ _ different
  funext q
  by_cases atK : q = k
  · subst q
    simp [Map.insert, different]
  · simp [Map.insert, atK]

theorem insertOverwrite : @collections::insert_overwrite#d.lemma.1@ := by
  intro m k v old _ _ _ _
  funext q
  by_cases atK : q = k <;> simp [Map.insert, atK]

theorem removeCommute : @collections::remove_commute#d.lemma.1@ := by
  intro m k v q _ _ _ _ different
  funext j
  by_cases atK : j = k
  · subst j
    simp [Map.insert, Map.remove, different]
  · simp [Map.insert, Map.remove, atK]

theorem removeOverride : @collections::remove_override#d.lemma.1@ := by
  intro m q v _ _ _
  funext j
  by_cases atQ : j = q <;> simp [Map.insert, Map.remove, atQ]

theorem removeAbsent : @collections::remove_absent#d.lemma.1@ := by
  intro m q _ _ missing
  funext j
  by_cases atQ : j = q
  · subst j
    cases lookup : m q with
    | none => simp [Map.remove]
    | some v =>
      exfalso
      exact missing (by simp [Set.contains, Map.dom, Map.contains, lookup])
  · simp [Map.remove, atQ]

theorem insertHere : @collections::insert_here#d.lemma.1@ := by
  intro m k v _ _ _
  simp [Map.get, Map.insert]

theorem insertKey : @collections::insert_here#d.lemma.2@ := by
  intro m k v _ _ _
  simp [Set.contains, Map.dom, Map.contains, Map.insert]

theorem insertUnrelated : @collections::insert_unrelated#d.lemma.1@ := by
  intro m k v q _ _ _ _ different
  simp [Map.get, Map.insert, Ne.symm different]

theorem insertUnrelatedKey : @collections::insert_unrelated#d.lemma.2@ := by
  intro m k v q _ _ _ _ different
  simp [Set.contains, Map.dom, Map.contains, Map.insert, Ne.symm different]

theorem emptyHasNoKey : @collections::empty_has_no_key#d.lemma.1@ := by
  intro k _
  simp [Set.contains, Map.dom, Map.contains, Map.empty]

theorem staysAbsent : @collections::other_key_stays_absent#d.lemma.1@ := by
  intro m q k v _ _ _ _ h
  simpa [Set.contains, Map.dom, Map.contains, Map.insert, Ne.symm h.1] using h.2

theorem removeNewPrecondition : @collections::remove_new#s1.precondition.1@ := by
  intro m k v _ _ _ missing _
  exact missing

theorem removeNew : @collections::remove_new#d.lemma.1@ := by
  intro m k v _ _ _ _ override absent
  exact override.trans absent

-- Read the same entry and its neighbors after each of the sequence edits
-- used in the implementation. Include the generated bounds for each read.
open Makoto.Seq

theorem concatLength : @collections::concat_length#d.lemma.1@ := by
  intro xs ys _ _
  exact len_concat xs ys

theorem concatBeforeIndex : @collections::concat_before#d.spec_wf.1@ := by
  intro xs ys j _ _ left hi
  exact ⟨left.1, hi⟩

theorem concatBeforeOriginal : @collections::concat_before#d.spec_wf.2@ := by
  intro xs ys j _ _ left _
  exact left

theorem concatAfterIndex : @collections::concat_after#d.spec_wf.1@ := by
  intro xs ys j _ _ right hi
  exact ⟨Int.add_nonneg right.1 (len_nonneg xs), hi⟩

theorem concatAfterOriginal : @collections::concat_after#d.spec_wf.2@ := by
  intro xs ys j _ _ right _
  exact right

theorem concatBefore : @collections::concat_before#d.lemma.1@ := by
  intro xs ys j _ _ left _
  exact get_concat_left xs ys left.2

theorem concatAfter : @collections::concat_after#d.lemma.1@ := by
  intro xs ys j _ _ right _
  rw [get_concat_right xs ys (by omega), Int.add_sub_cancel]

theorem pushedLength : @collections::last_after_push#d.lemma.1@ := by
  intro xs e _ _
  exact len_push xs e

theorem pushedLast : @collections::last_after_push#d.lemma.2@ := by
  intro xs e _ _
  exact get_push_last xs e

theorem pushedLastIndex : @collections::last_after_push#d.spec_wf.1@ := by
  intro xs e _ _ length
  exact ⟨len_nonneg xs, by omega⟩

theorem pushedPrefix : @collections::prefix_after_push#d.lemma.1@ := by
  intro xs e i _ _ pos
  exact get_push_prefix xs e pos.2

theorem pushedIndex : @collections::prefix_after_push#d.spec_wf.1@ := by
  intro xs e i _ _ pos
  rw [len_push]
  omega

theorem pushedOriginal : @collections::prefix_after_push#d.spec_wf.2@ := by
  intro xs e i _ _ pos
  exact pos

theorem sliceLength : @collections::sub_length#d.lemma.1@ := by
  intro xs i j _ h
  exact len_subrange xs h.1.1 h.1.2 h.2

theorem sliceLengthBounds : @collections::sub_length#d.spec_wf.1@ := by
  intro xs i j _ h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem sliceGet : @collections::sub_index#d.lemma.1@ := by
  intro xs i j k _ h _
  rw [get_subrange xs h.1.1.1 (by omega) (by omega), show i + (k - i) = k by omega]

theorem sliceBounds : @collections::sub_index#d.spec_wf.1@ := by
  intro xs i j k _ h
  omega

theorem sliceReadBounds : @collections::sub_index#d.spec_wf.2@ := by
  intro xs i j k _ h _
  omega

theorem sliceIndex : @collections::sub_index#d.spec_wf.3@ := by
  intro xs i j k _ h hi
  exact ⟨by omega, hi⟩

theorem sliceOriginal : @collections::sub_index#d.spec_wf.4@ := by
  intro xs i j k _ h _
  omega

theorem replacedLength : @collections::same_entry#d.lemma.2@ := by
  intro xs i v _ _ _
  exact len_update xs i v

theorem replacedLengthIndex : @collections::same_entry#d.spec_wf.3@ := by
  intro xs i v _ _ pos _
  exact pos

theorem sameEntry : @collections::same_entry#d.lemma.1@ := by
  intro xs i v _ _ pos
  exact get_update_hit xs v pos.1 pos.2

theorem sameEntryIndex : @collections::same_entry#d.spec_wf.1@ := by
  intro xs i v _ _ pos
  exact pos

theorem sameEntryRead : @collections::same_entry#d.spec_wf.2@ := by
  intro xs i v _ _ pos
  rwa [len_update]

theorem otherEntry : @collections::other_entry#d.lemma.1@ := by
  intro xs i j v _ _ _ _ different
  exact get_update_miss xs v different

theorem otherEntryIndex : @collections::other_entry#d.spec_wf.1@ := by
  intro xs i j v _ _ pos _ _
  exact pos

theorem otherEntryRead : @collections::other_entry#d.spec_wf.2@ := by
  intro xs i j v _ _ _ pos _
  rwa [len_update]

theorem otherEntryOriginal : @collections::other_entry#d.spec_wf.3@ := by
  intro xs i j v _ _ _ pos _
  exact pos

theorem sameCell : @collections::same_cell#d.lemma.1@ := by
  intro xs i v _ _ pos
  exact get_update_hit xs v pos.1 pos.2

theorem sameCellIndex : @collections::same_cell#d.spec_wf.1@ := by
  intro xs i v _ _ pos
  exact pos

theorem sameCellRead : @collections::same_cell#d.spec_wf.2@ := by
  intro xs i v _ _ pos
  rwa [len_update]

theorem otherCell : @collections::other_cell#d.lemma.1@ := by
  intro xs i j v _ _ _ _ different
  exact get_update_miss xs v different

theorem otherCellIndex : @collections::other_cell#d.spec_wf.1@ := by
  intro xs i j v _ _ pos _ _
  exact pos

theorem otherCellRead : @collections::other_cell#d.spec_wf.2@ := by
  intro xs i j v _ _ _ pos _
  rwa [len_update]

theorem otherCellOriginal : @collections::other_cell#d.spec_wf.3@ := by
  intro xs i j v _ _ _ pos _
  exact pos

run_cmd do
  checkNativeProofAxioms ``insertCommute
  checkNativeProofAxioms ``insertOverwrite
  checkNativeProofAxioms ``removeCommute
  checkNativeProofAxioms ``removeOverride
  checkNativeProofAxioms ``removeAbsent
  checkNativeProofAxioms ``insertHere
  checkNativeProofAxioms ``insertKey
  checkNativeProofAxioms ``insertUnrelated
  checkNativeProofAxioms ``insertUnrelatedKey
  checkNativeProofAxioms ``emptyHasNoKey
  checkNativeProofAxioms ``staysAbsent
  checkNativeProofAxioms ``removeNewPrecondition
  checkNativeProofAxioms ``removeNew
  checkNativeProofAxioms ``concatLength
  checkNativeProofAxioms ``concatBeforeIndex
  checkNativeProofAxioms ``concatBeforeOriginal
  checkNativeProofAxioms ``concatAfterIndex
  checkNativeProofAxioms ``concatAfterOriginal
  checkNativeProofAxioms ``concatBefore
  checkNativeProofAxioms ``concatAfter
  checkNativeProofAxioms ``pushedLength
  checkNativeProofAxioms ``pushedLast
  checkNativeProofAxioms ``pushedLastIndex
  checkNativeProofAxioms ``pushedPrefix
  checkNativeProofAxioms ``pushedIndex
  checkNativeProofAxioms ``pushedOriginal
  checkNativeProofAxioms ``sliceLength
  checkNativeProofAxioms ``sliceLengthBounds
  checkNativeProofAxioms ``sliceGet
  checkNativeProofAxioms ``sliceBounds
  checkNativeProofAxioms ``sliceReadBounds
  checkNativeProofAxioms ``sliceIndex
  checkNativeProofAxioms ``sliceOriginal
  checkNativeProofAxioms ``replacedLength
  checkNativeProofAxioms ``replacedLengthIndex
  checkNativeProofAxioms ``sameEntry
  checkNativeProofAxioms ``sameEntryIndex
  checkNativeProofAxioms ``sameEntryRead
  checkNativeProofAxioms ``otherEntry
  checkNativeProofAxioms ``otherEntryIndex
  checkNativeProofAxioms ``otherEntryRead
  checkNativeProofAxioms ``otherEntryOriginal
  checkNativeProofAxioms ``sameCell
  checkNativeProofAxioms ``sameCellIndex
  checkNativeProofAxioms ``sameCellRead
  checkNativeProofAxioms ``otherCell
  checkNativeProofAxioms ``otherCellIndex
  checkNativeProofAxioms ``otherCellRead
  checkNativeProofAxioms ``otherCellOriginal

end NativeProof.StoreLaws
