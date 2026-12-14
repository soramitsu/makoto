-- Obligations for updating an entry, then editing the selected bucket.
namespace NativeProof.CollectionReplace
open Makoto.Seq

-- The returned value is the first read of the value field. Only that field changes.

theorem setIndex : @collections::set_value#d.spec_wf.1@ := by
  intros
  assumption

theorem setUpdatedIndex : @collections::set_value#d.spec_wf.2@ := by
  intros
  rw [len_update]
  assumption

theorem setSourceLength : @collections::set_value#d.spec_wf.3@ := by
  intros
  assumption

theorem setUpdateIndex : @collections::set_value#s2.precondition.1@ := by
  intros
  assumption

theorem setPrevious : @collections::set_value#s3.postcondition.1@ := by
  iterate 15 intro
  intro read _ _ moved returned _ _ _
  rw [returned, moved, read]

theorem setKey : @collections::set_value#s3.postcondition.2@ := by
  iterate 17 intro
  intro written _ _ _ _ _
  rw [written]

theorem setBytes : @collections::set_value#s3.postcondition.3@ := by
  iterate 16 intro
  intro assigned written _ _ _ _ _
  rw [written, assigned]

theorem setUpdatedEntry : @collections::set_value#s3.postcondition.4@ := by
  iterate 12 intro
  intro bounds
  intros
  exact get_update_hit _ _ bounds.1 bounds.2

theorem setLength : @collections::set_value#s3.postcondition.5@ := by
  intros
  exact len_update _ _ _

run_cmd do
  checkNativeProofAxioms ``setIndex
  checkNativeProofAxioms ``setUpdatedIndex
  checkNativeProofAxioms ``setSourceLength
  checkNativeProofAxioms ``setUpdateIndex
  checkNativeProofAxioms ``setPrevious
  checkNativeProofAxioms ``setKey
  checkNativeProofAxioms ``setBytes
  checkNativeProofAxioms ``setUpdatedEntry
  checkNativeProofAxioms ``setLength

-- The initial index stays in bounds because the chain keeps its length.

theorem replaceOldValueIndex : @collections::replace_selected#d.spec_wf.1@ := by
  iterate 8 intro
  intro index _ _ _ upper
  intros
  exact ⟨index.1, upper⟩

theorem replaceNewKeyIndex : @collections::replace_selected#d.spec_wf.2@ := by
  iterate 8 intro
  intro index _ _ _ upper _ _ _ size
  intros
  rw [size]
  exact ⟨index.1, upper⟩

theorem replaceOldKeyIndex : @collections::replace_selected#d.spec_wf.3@ := by
  iterate 8 intro
  intro index _ _ _ upper
  intros
  exact ⟨index.1, upper⟩

theorem replaceNewValueIndex : @collections::replace_selected#d.spec_wf.4@ := by
  iterate 8 intro
  intro index _ _ _ upper _ _ _ size
  intros
  rw [size]
  exact ⟨index.1, upper⟩

theorem replaceNewEntryIndex : @collections::replace_selected#d.spec_wf.5@ := by
  iterate 8 intro
  intro index _ _ _ upper _ _ _ size
  intros
  rw [size]
  exact ⟨index.1, upper⟩

theorem replaceOldEntryIndex : @collections::replace_selected#d.spec_wf.6@ := by
  iterate 8 intro
  intro index _ _ _ upper
  intros
  exact ⟨index.1, upper⟩

theorem replaceBucketIndex : @collections::replace_selected#d.spec_wf.7@ := by
  iterate 11 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem replaceUpdatedIndex : @collections::replace_selected#d.spec_wf.8@ := by
  iterate 11 intro
  intro shape
  intros
  rw [len_update, shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem writeIndex0 : @collections::replace_selected#d.spec_wf.9@ := by
  iterate 11 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem updatedIndex0 : @collections::replace_selected#d.spec_wf.10@ := by
  iterate 11 intro
  intro shape
  intros
  rw [len_update, shape.1.1]
  decide

theorem originalIndex0 : @collections::replace_selected#d.spec_wf.11@ := by
  iterate 11 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem writeIndex1 : @collections::replace_selected#d.spec_wf.12@ := by
  iterate 11 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem updatedIndex1 : @collections::replace_selected#d.spec_wf.13@ := by
  iterate 11 intro
  intro shape
  intros
  rw [len_update, shape.1.1]
  decide

theorem originalIndex1 : @collections::replace_selected#d.spec_wf.14@ := by
  iterate 11 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem writeIndex2 : @collections::replace_selected#d.spec_wf.15@ := by
  iterate 11 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem updatedIndex2 : @collections::replace_selected#d.spec_wf.16@ := by
  iterate 11 intro
  intro shape
  intros
  rw [len_update, shape.1.1]
  decide

theorem originalIndex2 : @collections::replace_selected#d.spec_wf.17@ := by
  iterate 11 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem writeIndex3 : @collections::replace_selected#d.spec_wf.18@ := by
  iterate 11 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem updatedIndex3 : @collections::replace_selected#d.spec_wf.19@ := by
  iterate 11 intro
  intro shape
  intros
  rw [len_update, shape.1.1]
  decide

theorem originalIndex3 : @collections::replace_selected#d.spec_wf.20@ := by
  iterate 11 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

run_cmd do
  checkNativeProofAxioms ``replaceOldValueIndex
  checkNativeProofAxioms ``replaceNewKeyIndex
  checkNativeProofAxioms ``replaceOldKeyIndex
  checkNativeProofAxioms ``replaceNewValueIndex
  checkNativeProofAxioms ``replaceNewEntryIndex
  checkNativeProofAxioms ``replaceOldEntryIndex
  checkNativeProofAxioms ``replaceBucketIndex
  checkNativeProofAxioms ``replaceUpdatedIndex
  checkNativeProofAxioms ``writeIndex0
  checkNativeProofAxioms ``updatedIndex0
  checkNativeProofAxioms ``originalIndex0
  checkNativeProofAxioms ``writeIndex1
  checkNativeProofAxioms ``updatedIndex1
  checkNativeProofAxioms ``originalIndex1
  checkNativeProofAxioms ``writeIndex2
  checkNativeProofAxioms ``updatedIndex2
  checkNativeProofAxioms ``originalIndex2
  checkNativeProofAxioms ``writeIndex3
  checkNativeProofAxioms ``updatedIndex3
  checkNativeProofAxioms ``originalIndex3

theorem replaceBound : @collections::replace_selected#s0.bounds.1@ := by
  intros
  assumption

theorem setValueIndex : @collections::replace_selected#s1.precondition.1@ := by
  iterate 7 intro
  intro index _ _ _ upper _ _ _
  exact ⟨index.1, upper⟩

theorem replaceWriteIndex : @collections::replace_selected#s3.precondition.1@ := by
  iterate 15 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem missWriteIndex0 : @collections::replace_selected#s4.precondition.1@ := by
  iterate 15 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem missReadIndex0 : @collections::replace_selected#s4.precondition.2@ := by
  iterate 15 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem missWriteIndex1 : @collections::replace_selected#s5.precondition.1@ := by
  iterate 15 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem missReadIndex1 : @collections::replace_selected#s5.precondition.2@ := by
  iterate 15 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem missWriteIndex2 : @collections::replace_selected#s6.precondition.1@ := by
  iterate 15 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem missReadIndex2 : @collections::replace_selected#s6.precondition.2@ := by
  iterate 15 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

theorem missWriteIndex3 : @collections::replace_selected#s7.precondition.1@ := by
  iterate 15 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem missReadIndex3 : @collections::replace_selected#s7.precondition.2@ := by
  iterate 15 intro
  intro shape
  intros
  rw [shape.1.1]
  decide

run_cmd do
  checkNativeProofAxioms ``replaceBound
  checkNativeProofAxioms ``setValueIndex
  checkNativeProofAxioms ``replaceWriteIndex
  checkNativeProofAxioms ``missWriteIndex0
  checkNativeProofAxioms ``missReadIndex0
  checkNativeProofAxioms ``missWriteIndex1
  checkNativeProofAxioms ``missReadIndex1
  checkNativeProofAxioms ``missWriteIndex2
  checkNativeProofAxioms ``missReadIndex2
  checkNativeProofAxioms ``missWriteIndex3
  checkNativeProofAxioms ``missReadIndex3

-- Follow the loan back into the rebuilt chain. Derive the selected read and
-- the four disjoint reads from the sequence update laws.

theorem replacePrevious : @collections::replace_selected#s8.postcondition.1@ := by
  iterate 17 intro
  intro loan _ _ _ _ read
  iterate 5 intro
  intro moved returned
  intros
  rw [returned, moved, read, loan]

theorem replaceLength : @collections::replace_selected#s8.postcondition.2@ := by
  iterate 27 intro
  intro written
  intros
  rw [written]
  exact len_update _ _ _

theorem replaceKey : @collections::replace_selected#s8.postcondition.3@ := by
  iterate 17 intro
  intro loan index upper _ _ _ key _ _ _ written
  intros
  rw [written, ← loan]
  dsimp only [Makoto.V2.list_set]
  rw [get_update_hit _ _ index.1 upper]
  exact key

theorem replaceBytes : @collections::replace_selected#s8.postcondition.4@ := by
  iterate 17 intro
  intro loan index upper _ _ _ _ bytes _ _ written
  intros
  rw [written, ← loan]
  dsimp only [Makoto.V2.list_set]
  rw [get_update_hit _ _ index.1 upper]
  exact bytes

theorem replaceEntries : @collections::replace_selected#s8.postcondition.5@ := by
  iterate 17 intro
  intro loan index upper _ _ _ _ _ _ _ written
  intros
  rw [written, ← loan]
  dsimp only [Makoto.V2.list_set]
  rw [get_update_hit _ _ index.1 upper]

theorem replaceBucket : @collections::replace_selected#s8.postcondition.6@ := by
  iterate 15 intro
  intro shape
  intros
  exact get_update_hit _ _ shape.1.2 (by rw [shape.1.1]; exact shape.2)

theorem preserveOther0 : @collections::replace_selected#s8.postcondition.7@ := by
  iterate 36 intro
  intro different
  rw [get_update_miss _ _ different]

theorem preserveOther1 : @collections::replace_selected#s8.postcondition.8@ := by
  iterate 36 intro
  intro different
  rw [get_update_miss _ _ different]

theorem preserveOther2 : @collections::replace_selected#s8.postcondition.9@ := by
  iterate 36 intro
  intro different
  rw [get_update_miss _ _ different]

theorem preserveOther3 : @collections::replace_selected#s8.postcondition.10@ := by
  iterate 36 intro
  intro different
  rw [get_update_miss _ _ different]

run_cmd do
  checkNativeProofAxioms ``replacePrevious
  checkNativeProofAxioms ``replaceLength
  checkNativeProofAxioms ``replaceKey
  checkNativeProofAxioms ``replaceBytes
  checkNativeProofAxioms ``replaceEntries
  checkNativeProofAxioms ``replaceBucket
  checkNativeProofAxioms ``preserveOther0
  checkNativeProofAxioms ``preserveOther1
  checkNativeProofAxioms ``preserveOther2
  checkNativeProofAxioms ``preserveOther3

-- Removing i keeps the prefix ending at i and the suffix starting at i + 1.

theorem eraseBucketIndex : @collections::erase_selected#d.spec_wf.1@ := by
  iterate 7 intro
  intro shape
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem eraseEntryIndex : @collections::erase_selected#d.spec_wf.2@ := by
  iterate 7 intro
  intro index _ _ selected _ _
  exact ⟨index.1, selected.2⟩

theorem erasePrefix : @collections::erase_selected#d.spec_wf.3@ := by
  iterate 7 intro
  intro index _ _ selected _ _ _
  exact ⟨by decide, index.1, Int.le_of_lt selected.2⟩

theorem eraseSuffix : @collections::erase_selected#d.spec_wf.4@ := by
  iterate 7 intro
  intro index _ _ selected _ _ _
  exact ⟨Int.add_nonneg index.1 (by decide), selected.2, Int.le_refl _⟩

theorem eraseWriteIndex : @collections::erase_selected#d.spec_wf.5@ := by
  iterate 9 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem eraseUpdatedIndex : @collections::erase_selected#d.spec_wf.6@ := by
  iterate 9 intro
  intro shape
  intros
  rw [len_update, shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem eraseBound : @collections::erase_selected#s0.precondition.1@ := by
  iterate 8 intro
  intro selected
  exact selected.2

theorem eraseUpdateIndex : @collections::erase_selected#s2.precondition.1@ := by
  iterate 12 intro
  intro shape
  intros
  rw [shape.1.1]
  exact ⟨shape.1.2, shape.2⟩

theorem eraseRemoved : @collections::erase_selected#s3.postcondition.1@ := by
  iterate 16 intro
  intro read _ _ _ moved returned _ _
  rw [returned, moved, read]

theorem eraseRemaining : @collections::erase_selected#s3.postcondition.2@ := by
  iterate 17 intro
  intro rest _ written _ _ _ _
  rw [written, rest]

theorem eraseBucket : @collections::erase_selected#s3.postcondition.3@ := by
  iterate 12 intro
  intro shape
  intros
  exact get_update_hit _ _ shape.1.2 (by rw [shape.1.1]; exact shape.2)

run_cmd do
  checkNativeProofAxioms ``eraseBucketIndex
  checkNativeProofAxioms ``eraseEntryIndex
  checkNativeProofAxioms ``erasePrefix
  checkNativeProofAxioms ``eraseSuffix
  checkNativeProofAxioms ``eraseWriteIndex
  checkNativeProofAxioms ``eraseUpdatedIndex
  checkNativeProofAxioms ``eraseBound
  checkNativeProofAxioms ``eraseUpdateIndex
  checkNativeProofAxioms ``eraseRemoved
  checkNativeProofAxioms ``eraseRemaining
  checkNativeProofAxioms ``eraseBucket

end NativeProof.CollectionReplace
