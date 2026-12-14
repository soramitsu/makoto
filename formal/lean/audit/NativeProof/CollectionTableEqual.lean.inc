-- The fold and validity calls use the length of the old chain for
-- both inputs. Equality of elements supplies the new chain's bound.
namespace NativeProof.CollectionTableEqual
open Makoto.Seq MakotoPkg.m_collections

-- Compare bucket 0.
theorem validSame0 : @collections::table_equal#s0.precondition.1@ := by
  intros
  assumption

theorem validRange0 : @collections::table_equal#s0.precondition.2@ := by
  iterate 5 intro
  intro same _ _ _
  rw [same]
  exact ⟨⟨len_nonneg _, Int.le_refl _⟩, Int.le_refl _⟩

theorem chainValid0 : @collections::table_equal#s0.precondition.3@ := by
  iterate 4 intro
  intro valid _ _ _ _
  exact valid.1.1.1

theorem foldSame0 : @collections::table_equal#s1.precondition.1@ := by
  intros
  assumption

theorem foldRange0 : @collections::table_equal#s1.precondition.2@ := by
  iterate 5 intro
  intro same _ _ _ _
  rw [same]
  exact ⟨⟨len_nonneg _, Int.le_refl _⟩, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``validSame0
  checkNativeProofAxioms ``validRange0
  checkNativeProofAxioms ``chainValid0
  checkNativeProofAxioms ``foldSame0
  checkNativeProofAxioms ``foldRange0

-- Compare bucket 1.
theorem validSame1 : @collections::table_equal#s3.precondition.1@ := by
  intros
  assumption

theorem validRange1 : @collections::table_equal#s3.precondition.2@ := by
  iterate 7 intro
  intro same
  intros
  rw [same]
  exact ⟨⟨len_nonneg _, Int.le_refl _⟩, Int.le_refl _⟩

theorem chainValid1 : @collections::table_equal#s3.precondition.3@ := by
  iterate 5 intro
  intro valid
  intros
  exact valid.1.1.2

theorem foldSame1 : @collections::table_equal#s4.precondition.1@ := by
  intros
  assumption

theorem foldRange1 : @collections::table_equal#s4.precondition.2@ := by
  iterate 7 intro
  intro same
  intros
  rw [same]
  exact ⟨⟨len_nonneg _, Int.le_refl _⟩, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``validSame1
  checkNativeProofAxioms ``validRange1
  checkNativeProofAxioms ``chainValid1
  checkNativeProofAxioms ``foldSame1
  checkNativeProofAxioms ``foldRange1

-- Compare bucket 2.
theorem validSame2 : @collections::table_equal#s6.precondition.1@ := by
  intros
  assumption

theorem validRange2 : @collections::table_equal#s6.precondition.2@ := by
  iterate 9 intro
  intro same
  intros
  rw [same]
  exact ⟨⟨len_nonneg _, Int.le_refl _⟩, Int.le_refl _⟩

theorem chainValid2 : @collections::table_equal#s6.precondition.3@ := by
  iterate 6 intro
  intro valid
  intros
  exact valid.1.2

theorem foldSame2 : @collections::table_equal#s7.precondition.1@ := by
  intros
  assumption

theorem foldRange2 : @collections::table_equal#s7.precondition.2@ := by
  iterate 9 intro
  intro same
  intros
  rw [same]
  exact ⟨⟨len_nonneg _, Int.le_refl _⟩, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``validSame2
  checkNativeProofAxioms ``validRange2
  checkNativeProofAxioms ``chainValid2
  checkNativeProofAxioms ``foldSame2
  checkNativeProofAxioms ``foldRange2

-- Compare bucket 3.
theorem validSame3 : @collections::table_equal#s9.precondition.1@ := by
  intros
  assumption

theorem validRange3 : @collections::table_equal#s9.precondition.2@ := by
  iterate 11 intro
  intro same
  intros
  rw [same]
  exact ⟨⟨len_nonneg _, Int.le_refl _⟩, Int.le_refl _⟩

theorem chainValid3 : @collections::table_equal#s9.precondition.3@ := by
  iterate 7 intro
  intro valid
  intros
  exact valid.2

theorem foldSame3 : @collections::table_equal#s10.precondition.1@ := by
  intros
  assumption

theorem foldRange3 : @collections::table_equal#s10.precondition.2@ := by
  iterate 11 intro
  intro same
  intros
  rw [same]
  exact ⟨⟨len_nonneg _, Int.le_refl _⟩, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``validSame3
  checkNativeProofAxioms ``validRange3
  checkNativeProofAxioms ``chainValid3
  checkNativeProofAxioms ``foldSame3
  checkNativeProofAxioms ``foldRange3

end NativeProof.CollectionTableEqual
