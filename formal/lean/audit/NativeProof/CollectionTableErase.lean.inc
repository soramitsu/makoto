-- Each erase_level call consumes the output of the preceding call.
-- Before reaching b the key is absent and both folds agree. Afterwards
-- the new fold is the old fold with that key removed.
namespace NativeProof.CollectionTableErase
open Makoto.Seq MakotoPkg.m_collections

-- The call to other_cell at index 0 requires a different selected bucket.
theorem selectedRange0 : @collections::erase_table#s1.precondition.1@ := by
  intros
  omega

theorem otherRange0 : @collections::erase_table#s1.precondition.2@ := by
  intros
  omega

theorem different0 : @collections::erase_table#s1.precondition.3@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``selectedRange0
  checkNativeProofAxioms ``otherRange0
  checkNativeProofAxioms ``different0

-- The call to other_cell at index 1 requires a different selected bucket.
theorem selectedRange1 : @collections::erase_table#s3.precondition.1@ := by
  intros
  omega

theorem otherRange1 : @collections::erase_table#s3.precondition.2@ := by
  intros
  omega

theorem different1 : @collections::erase_table#s3.precondition.3@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``selectedRange1
  checkNativeProofAxioms ``otherRange1
  checkNativeProofAxioms ``different1

-- The call to other_cell at index 2 requires a different selected bucket.
theorem selectedRange2 : @collections::erase_table#s5.precondition.1@ := by
  intros
  omega

theorem otherRange2 : @collections::erase_table#s5.precondition.2@ := by
  intros
  omega

theorem different2 : @collections::erase_table#s5.precondition.3@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``selectedRange2
  checkNativeProofAxioms ``otherRange2
  checkNativeProofAxioms ``different2

-- The call to other_cell at index 3 requires a different selected bucket.
theorem selectedRange3 : @collections::erase_table#s7.precondition.1@ := by
  intros
  omega

theorem otherRange3 : @collections::erase_table#s7.precondition.2@ := by
  intros
  omega

theorem different3 : @collections::erase_table#s7.precondition.3@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``selectedRange3
  checkNativeProofAxioms ``otherRange3
  checkNativeProofAxioms ``different3

-- Pass the selected entry, slice and accumulated maps to level 0.
theorem valid0 : @collections::erase_table#s9.precondition.1@ := by
  iterate 8 intro
  intro valid
  intros
  exact valid.1.1.1

theorem hash0 : @collections::erase_table#s9.precondition.2@ := by
  iterate 9 intro
  intro hash
  intros
  exact hash.2

theorem entry0 : @collections::erase_table#s9.precondition.3@ := by
  iterate 10 intro
  intro entry
  iterate 11 intro
  intro selected
  rw [selected] at entry
  exact entry

theorem slice0 : @collections::erase_table#s9.precondition.4@ := by
  iterate 11 intro
  intro slice
  iterate 10 intro
  intro selected
  rw [selected] at slice
  exact slice

theorem other0 : @collections::erase_table#s9.precondition.5@ := by
  iterate 12 intro
  intro write _ other
  iterate 7 intro
  intro different
  rw [write]
  exact other different

theorem initialMaps : @collections::erase_table#s9.precondition.6@ := by
  iterate 21 intro
  intro empty
  intro _
  exact ⟨empty, rfl⟩

theorem beforeFirst : @collections::erase_table#s9.precondition.7@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``valid0
  checkNativeProofAxioms ``hash0
  checkNativeProofAxioms ``entry0
  checkNativeProofAxioms ``slice0
  checkNativeProofAxioms ``other0
  checkNativeProofAxioms ``initialMaps
  checkNativeProofAxioms ``beforeFirst

-- Pass the selected entry, slice and accumulated maps to level 1.
theorem valid1 : @collections::erase_table#s12.precondition.1@ := by
  iterate 10 intro
  intro valid
  intros
  exact valid.1.1.2

theorem hash1 : @collections::erase_table#s12.precondition.2@ := by
  iterate 11 intro
  intro hash
  intros
  exact hash.2

theorem entry1 : @collections::erase_table#s12.precondition.3@ := by
  iterate 12 intro
  intro entry
  iterate 18 intro
  intro selected
  rw [selected] at entry
  exact entry

theorem slice1 : @collections::erase_table#s12.precondition.4@ := by
  iterate 13 intro
  intro slice
  iterate 17 intro
  intro selected
  rw [selected] at slice
  exact slice

theorem other1 : @collections::erase_table#s12.precondition.5@ := by
  iterate 14 intro
  intro write _ _ _ other
  iterate 12 intro
  intro different
  rw [write]
  exact other different

theorem before1 : @collections::erase_table#s12.precondition.6@ := by
  iterate 25 intro
  intro before _ oldMap _ newMap _
  intro order
  rw [oldMap, newMap]
  exact before (by omega)

theorem after1 : @collections::erase_table#s12.precondition.7@ := by
  iterate 26 intro
  intro after oldMap _ newMap _
  intro order
  rw [oldMap, newMap]
  exact after (by omega)

run_cmd do
  checkNativeProofAxioms ``valid1
  checkNativeProofAxioms ``hash1
  checkNativeProofAxioms ``entry1
  checkNativeProofAxioms ``slice1
  checkNativeProofAxioms ``other1
  checkNativeProofAxioms ``before1
  checkNativeProofAxioms ``after1

-- Pass the selected entry, slice and accumulated maps to level 2.
theorem valid2 : @collections::erase_table#s15.precondition.1@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.1.2

theorem hash2 : @collections::erase_table#s15.precondition.2@ := by
  iterate 13 intro
  intro hash
  intros
  exact hash.2

theorem entry2 : @collections::erase_table#s15.precondition.3@ := by
  iterate 14 intro
  intro entry
  iterate 25 intro
  intro selected
  rw [selected] at entry
  exact entry

theorem slice2 : @collections::erase_table#s15.precondition.4@ := by
  iterate 15 intro
  intro slice
  iterate 24 intro
  intro selected
  rw [selected] at slice
  exact slice

theorem other2 : @collections::erase_table#s15.precondition.5@ := by
  iterate 16 intro
  intro write
  iterate 5 intro
  intro other
  iterate 17 intro
  intro different
  rw [write]
  exact other different

theorem before2 : @collections::erase_table#s15.precondition.6@ := by
  iterate 34 intro
  intro before _ oldMap _ newMap _
  intro order
  rw [oldMap, newMap]
  exact before (by omega)

theorem after2 : @collections::erase_table#s15.precondition.7@ := by
  iterate 35 intro
  intro after oldMap _ newMap _
  intro order
  rw [oldMap, newMap]
  exact after (by omega)

run_cmd do
  checkNativeProofAxioms ``valid2
  checkNativeProofAxioms ``hash2
  checkNativeProofAxioms ``entry2
  checkNativeProofAxioms ``slice2
  checkNativeProofAxioms ``other2
  checkNativeProofAxioms ``before2
  checkNativeProofAxioms ``after2

-- Pass the selected entry, slice and accumulated maps to level 3.
theorem valid3 : @collections::erase_table#s18.precondition.1@ := by
  iterate 14 intro
  intro valid
  intros
  exact valid.2

theorem hash3 : @collections::erase_table#s18.precondition.2@ := by
  iterate 15 intro
  intro hash
  intros
  exact hash.2

theorem entry3 : @collections::erase_table#s18.precondition.3@ := by
  iterate 16 intro
  intro entry
  iterate 32 intro
  intro selected
  rw [selected] at entry
  exact entry

theorem slice3 : @collections::erase_table#s18.precondition.4@ := by
  iterate 17 intro
  intro slice
  iterate 31 intro
  intro selected
  rw [selected] at slice
  exact slice

theorem other3 : @collections::erase_table#s18.precondition.5@ := by
  iterate 18 intro
  intro write
  iterate 7 intro
  intro other
  iterate 22 intro
  intro different
  rw [write]
  exact other different

theorem before3 : @collections::erase_table#s18.precondition.6@ := by
  iterate 43 intro
  intro before _ oldMap _ newMap _
  intro order
  rw [oldMap, newMap]
  exact before (by omega)

theorem after3 : @collections::erase_table#s18.precondition.7@ := by
  iterate 44 intro
  intro after oldMap _ newMap _
  intro order
  rw [oldMap, newMap]
  exact after (by omega)

run_cmd do
  checkNativeProofAxioms ``valid3
  checkNativeProofAxioms ``hash3
  checkNativeProofAxioms ``entry3
  checkNativeProofAxioms ``slice3
  checkNativeProofAxioms ``other3
  checkNativeProofAxioms ``before3
  checkNativeProofAxioms ``after3

end NativeProof.CollectionTableErase
