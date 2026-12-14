-- Each table search visits four chains in order. A miss at the
-- selected bucket requires absence in the map built by earlier chains.
-- Use their membership equivalences with the actual branch equations.
namespace NativeProof.CollectionTableSearch
open Makoto.Seq MakotoPkg.m_collections

-- Hit path at bucket 0.
theorem hit0Index : @collections::table_hit#s1.precondition.1@ := by
  iterate 8 intro
  intro entry selected
  rw [selected] at entry
  exact ⟨entry.1, Int.le_refl _⟩

theorem hit0Valid : @collections::table_hit#s1.precondition.2@ := by
  iterate 6 intro
  intro valid _ _ _
  exact valid.1.1.1

theorem hit0OtherCount : @collections::table_hit#s2.precondition.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem hit0OtherValid : @collections::table_hit#s2.precondition.2@ := by
  iterate 6 intro
  intro valid _ _ _
  exact valid.1.1.1

theorem hit0OtherHash : @collections::table_hit#s2.precondition.3@ := by
  iterate 7 intro
  intro hash _ different
  rw [hash.2]
  exact different

run_cmd do
  checkNativeProofAxioms ``hit0Index
  checkNativeProofAxioms ``hit0Valid
  checkNativeProofAxioms ``hit0OtherCount
  checkNativeProofAxioms ``hit0OtherValid
  checkNativeProofAxioms ``hit0OtherHash

-- Hit path at bucket 1.
theorem hit1Index : @collections::table_hit#s5.precondition.1@ := by
  iterate 9 intro
  intro entry
  iterate 6 intro
  intro selected
  rw [selected] at entry
  exact ⟨entry.1, Int.le_refl _⟩

theorem hit1Valid : @collections::table_hit#s5.precondition.2@ := by
  iterate 7 intro
  intro valid
  intros
  exact valid.1.1.2

theorem hit1OtherCount : @collections::table_hit#s6.precondition.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem hit1OtherValid : @collections::table_hit#s6.precondition.2@ := by
  iterate 7 intro
  intro valid
  intros
  exact valid.1.1.2

theorem hit1OtherHash : @collections::table_hit#s6.precondition.3@ := by
  iterate 8 intro
  intro hash
  iterate 7 intro
  intro different
  rw [hash.2]
  exact different

run_cmd do
  checkNativeProofAxioms ``hit1Index
  checkNativeProofAxioms ``hit1Valid
  checkNativeProofAxioms ``hit1OtherCount
  checkNativeProofAxioms ``hit1OtherValid
  checkNativeProofAxioms ``hit1OtherHash

-- Hit path at bucket 2.
theorem hit2Index : @collections::table_hit#s9.precondition.1@ := by
  iterate 10 intro
  intro entry
  iterate 12 intro
  intro selected
  rw [selected] at entry
  exact ⟨entry.1, Int.le_refl _⟩

theorem hit2Valid : @collections::table_hit#s9.precondition.2@ := by
  iterate 8 intro
  intro valid
  intros
  exact valid.1.2

theorem hit2OtherCount : @collections::table_hit#s10.precondition.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem hit2OtherValid : @collections::table_hit#s10.precondition.2@ := by
  iterate 8 intro
  intro valid
  intros
  exact valid.1.2

theorem hit2OtherHash : @collections::table_hit#s10.precondition.3@ := by
  iterate 9 intro
  intro hash
  iterate 13 intro
  intro different
  rw [hash.2]
  exact different

run_cmd do
  checkNativeProofAxioms ``hit2Index
  checkNativeProofAxioms ``hit2Valid
  checkNativeProofAxioms ``hit2OtherCount
  checkNativeProofAxioms ``hit2OtherValid
  checkNativeProofAxioms ``hit2OtherHash

-- Hit path at bucket 3.
theorem hit3Index : @collections::table_hit#s13.precondition.1@ := by
  iterate 11 intro
  intro entry
  iterate 18 intro
  intro selected
  rw [selected] at entry
  exact ⟨entry.1, Int.le_refl _⟩

theorem hit3Valid : @collections::table_hit#s13.precondition.2@ := by
  iterate 9 intro
  intro valid
  intros
  exact valid.2

theorem hit3OtherCount : @collections::table_hit#s14.precondition.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem hit3OtherValid : @collections::table_hit#s14.precondition.2@ := by
  iterate 9 intro
  intro valid
  intros
  exact valid.2

theorem hit3OtherHash : @collections::table_hit#s14.precondition.3@ := by
  iterate 10 intro
  intro hash
  iterate 19 intro
  intro different
  rw [hash.2]
  exact different

run_cmd do
  checkNativeProofAxioms ``hit3Index
  checkNativeProofAxioms ``hit3Valid
  checkNativeProofAxioms ``hit3OtherCount
  checkNativeProofAxioms ``hit3OtherValid
  checkNativeProofAxioms ``hit3OtherHash

-- Miss path at bucket 0.
theorem miss0Count : @collections::table_miss#s2.precondition.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem miss0Absent : @collections::table_miss#s2.precondition.2@ := by
  iterate 7 intro
  intro absent _ selected
  rw [selected] at absent
  exact absent

theorem miss0Prior : @collections::table_miss#s2.precondition.3@ := by
  intros
  assumption

theorem miss0OtherCount : @collections::table_miss#s3.precondition.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem miss0OtherValid : @collections::table_miss#s3.precondition.2@ := by
  iterate 5 intro
  intro valid _ _ _ _
  exact valid.1.1.1

theorem miss0OtherHash : @collections::table_miss#s3.precondition.3@ := by
  iterate 6 intro
  intro hash _ _ different
  rw [hash.2]
  exact different

run_cmd do
  checkNativeProofAxioms ``miss0Count
  checkNativeProofAxioms ``miss0Absent
  checkNativeProofAxioms ``miss0Prior
  checkNativeProofAxioms ``miss0OtherCount
  checkNativeProofAxioms ``miss0OtherValid
  checkNativeProofAxioms ``miss0OtherHash

-- Miss path at bucket 1.
theorem miss1Count : @collections::table_miss#s6.precondition.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem miss1Absent : @collections::table_miss#s6.precondition.2@ := by
  iterate 8 intro
  intro absent
  iterate 7 intro
  intro selected
  rw [selected] at absent
  exact absent

theorem miss1Prior : @collections::table_miss#s6.precondition.3@ := by
  iterate 9 intro
  intro empty _ _ _ skip0 map0 _ selected
  intro member
  rw [map0] at member
  have member := (skip0 (by omega)).mp member
  exact empty member

theorem miss1OtherCount : @collections::table_miss#s7.precondition.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem miss1OtherValid : @collections::table_miss#s7.precondition.2@ := by
  iterate 6 intro
  intro valid
  intros
  exact valid.1.1.2

theorem miss1OtherHash : @collections::table_miss#s7.precondition.3@ := by
  iterate 7 intro
  intro hash
  iterate 8 intro
  intro different
  rw [hash.2]
  exact different

run_cmd do
  checkNativeProofAxioms ``miss1Count
  checkNativeProofAxioms ``miss1Absent
  checkNativeProofAxioms ``miss1Prior
  checkNativeProofAxioms ``miss1OtherCount
  checkNativeProofAxioms ``miss1OtherValid
  checkNativeProofAxioms ``miss1OtherHash

-- Miss path at bucket 2.
theorem miss2Count : @collections::table_miss#s10.precondition.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem miss2Absent : @collections::table_miss#s10.precondition.2@ := by
  iterate 9 intro
  intro absent
  iterate 13 intro
  intro selected
  rw [selected] at absent
  exact absent

theorem miss2Prior : @collections::table_miss#s10.precondition.3@ := by
  iterate 10 intro
  intro empty _ _ _ skip0 map0 _ _ _ _ skip1 map1 _ selected
  intro member
  rw [map1] at member
  have member := (skip1 (by omega)).mp member
  rw [map0] at member
  have member := (skip0 (by omega)).mp member
  exact empty member

theorem miss2OtherCount : @collections::table_miss#s11.precondition.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem miss2OtherValid : @collections::table_miss#s11.precondition.2@ := by
  iterate 7 intro
  intro valid
  intros
  exact valid.1.2

theorem miss2OtherHash : @collections::table_miss#s11.precondition.3@ := by
  iterate 8 intro
  intro hash
  iterate 14 intro
  intro different
  rw [hash.2]
  exact different

run_cmd do
  checkNativeProofAxioms ``miss2Count
  checkNativeProofAxioms ``miss2Absent
  checkNativeProofAxioms ``miss2Prior
  checkNativeProofAxioms ``miss2OtherCount
  checkNativeProofAxioms ``miss2OtherValid
  checkNativeProofAxioms ``miss2OtherHash

-- Miss path at bucket 3.
theorem miss3Count : @collections::table_miss#s14.precondition.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem miss3Absent : @collections::table_miss#s14.precondition.2@ := by
  iterate 10 intro
  intro absent
  iterate 19 intro
  intro selected
  rw [selected] at absent
  exact absent

theorem miss3Prior : @collections::table_miss#s14.precondition.3@ := by
  iterate 11 intro
  intro empty _ _ _ skip0 map0 _ _ _ _ skip1 map1
  iterate 4 intro
  intro skip2 map2 _ selected
  intro member
  rw [map2] at member
  have member := (skip2 (by omega)).mp member
  rw [map1] at member
  have member := (skip1 (by omega)).mp member
  rw [map0] at member
  have member := (skip0 (by omega)).mp member
  exact empty member

theorem miss3OtherCount : @collections::table_miss#s15.precondition.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem miss3OtherValid : @collections::table_miss#s15.precondition.2@ := by
  iterate 8 intro
  intro valid
  intros
  exact valid.2

theorem miss3OtherHash : @collections::table_miss#s15.precondition.3@ := by
  iterate 9 intro
  intro hash
  iterate 20 intro
  intro different
  rw [hash.2]
  exact different

run_cmd do
  checkNativeProofAxioms ``miss3Count
  checkNativeProofAxioms ``miss3Absent
  checkNativeProofAxioms ``miss3Prior
  checkNativeProofAxioms ``miss3OtherCount
  checkNativeProofAxioms ``miss3OtherValid
  checkNativeProofAxioms ``miss3OtherHash

end NativeProof.CollectionTableSearch
