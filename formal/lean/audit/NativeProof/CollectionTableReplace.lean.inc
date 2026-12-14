-- Replacement preserves the selected chain length. Use the old key
-- and new value at the found index in the selected fold equation.
-- In each branch, compose that equation with all three other folds.
namespace NativeProof.CollectionTableReplace
open Makoto.Seq MakotoPkg.m_collections

theorem originalView : @collections::replaced_table#s5.assert.1@ := by
  iterate 27 intro
  intro map0 _ map1 _ map2 _ map3 _ map4 _
  rw [map4, map3, map2, map1, map0]
  rfl

run_cmd do
  checkNativeProofAxioms ``originalView

-- Selected bucket 0.
theorem branch0Chain0Index : @collections::replaced_table#s7.precondition.1@ := by
  iterate 18 intro
  intro entry
  iterate 19 intro
  intro selected
  rw [selected] at entry
  exact entry

theorem branch0Chain0Update : @collections::replaced_table#s7.precondition.2@ := by
  iterate 22 intro
  intro update
  iterate 15 intro
  intro selected
  rw [← selected]
  exact update

theorem branch0Chain0Key : @collections::replaced_table#s7.precondition.3@ := by
  iterate 19 intro
  intro oldKey newKey
  iterate 17 intro
  intro selected
  rw [← selected]
  exact newKey.trans oldKey.symm

theorem branch0Chain0Count : @collections::replaced_table#s7.precondition.4@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem branch0Chain0Valid : @collections::replaced_table#s7.precondition.5@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.1.1.1

theorem branch0Chain1Unchanged : @collections::replaced_table#s8.precondition.1@ := by
  iterate 24 intro
  intro keep
  iterate 13 intro
  intro selected _ _ _
  exact keep (by omega)

theorem branch0Chain1Valid : @collections::replaced_table#s8.precondition.2@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.1.1.2

theorem branch0Chain1Hash : @collections::replaced_table#s8.precondition.3@ := by
  iterate 17 intro
  intro hash
  iterate 20 intro
  intro selected _ _ _
  rw [hash, selected]
  decide

theorem branch0Chain2Unchanged : @collections::replaced_table#s9.precondition.1@ := by
  iterate 25 intro
  intro keep
  iterate 12 intro
  intro selected
  intros
  exact keep (by omega)

theorem branch0Chain2Valid : @collections::replaced_table#s9.precondition.2@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.1.2

theorem branch0Chain2Hash : @collections::replaced_table#s9.precondition.3@ := by
  iterate 17 intro
  intro hash
  iterate 20 intro
  intro selected
  intros
  rw [hash, selected]
  decide

theorem branch0Chain3Unchanged : @collections::replaced_table#s10.precondition.1@ := by
  iterate 26 intro
  intro keep
  iterate 11 intro
  intro selected
  intros
  exact keep (by omega)

theorem branch0Chain3Valid : @collections::replaced_table#s10.precondition.2@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.2

theorem branch0Chain3Hash : @collections::replaced_table#s10.precondition.3@ := by
  iterate 17 intro
  intro hash
  iterate 20 intro
  intro selected
  intros
  rw [hash, selected]
  decide

theorem validAfter0 : @collections::replaced_table#s11.assert.1@ := by
  iterate 18 intro
  intro entry
  iterate 19 intro
  intro selected chain0 _ _ chain1 _ chain2 _ chain3 _
  rw [selected] at entry
  rw [← entry.2] at chain0
  exact ⟨⟨⟨chain0, chain1⟩, chain2⟩, chain3⟩

theorem viewAfter0 : @collections::replaced_table#s12.assert.1@ := by
  iterate 18 intro
  intro entry oldKey _ newValue
  iterate 5 intro
  intro map0 _ map1 _ map2 _ map3 _ map4 _ oldView selected
  intro _ _ fold0 _ fold1 _ fold2 _ fold3 _
  rw [oldView]
  unfold sf_0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577
  rw [selected] at entry oldKey newValue
  have changed := fold0 entry.1.2
  rw [oldKey, newValue] at changed
  rw [entry.2]
  rw [← map0, changed, ← map1, fold1, ← map2, fold2, ← map3, fold3, ← map4]

run_cmd do
  checkNativeProofAxioms ``branch0Chain0Index
  checkNativeProofAxioms ``branch0Chain0Update
  checkNativeProofAxioms ``branch0Chain0Key
  checkNativeProofAxioms ``branch0Chain0Count
  checkNativeProofAxioms ``branch0Chain0Valid
  checkNativeProofAxioms ``branch0Chain1Unchanged
  checkNativeProofAxioms ``branch0Chain1Valid
  checkNativeProofAxioms ``branch0Chain1Hash
  checkNativeProofAxioms ``branch0Chain2Unchanged
  checkNativeProofAxioms ``branch0Chain2Valid
  checkNativeProofAxioms ``branch0Chain2Hash
  checkNativeProofAxioms ``branch0Chain3Unchanged
  checkNativeProofAxioms ``branch0Chain3Valid
  checkNativeProofAxioms ``branch0Chain3Hash
  checkNativeProofAxioms ``validAfter0
  checkNativeProofAxioms ``viewAfter0

-- Selected bucket 1.
theorem branch1Chain0Unchanged : @collections::replaced_table#s14.precondition.1@ := by
  iterate 23 intro
  intro keep
  iterate 15 intro
  intro selected
  exact keep (by omega)

theorem branch1Chain0Valid : @collections::replaced_table#s14.precondition.2@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.1.1.1

theorem branch1Chain1Index : @collections::replaced_table#s15.precondition.1@ := by
  iterate 18 intro
  intro entry
  iterate 20 intro
  intro selected _ _
  rw [selected] at entry
  exact entry

theorem branch1Chain1Update : @collections::replaced_table#s15.precondition.2@ := by
  iterate 22 intro
  intro update
  iterate 16 intro
  intro selected _ _
  rw [← selected]
  exact update

theorem branch1Chain1Key : @collections::replaced_table#s15.precondition.3@ := by
  iterate 19 intro
  intro oldKey newKey
  iterate 18 intro
  intro selected _ _
  rw [← selected]
  exact newKey.trans oldKey.symm

theorem branch1Chain1Count : @collections::replaced_table#s15.precondition.4@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem branch1Chain1Valid : @collections::replaced_table#s15.precondition.5@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.1.1.2

theorem branch1Chain2Unchanged : @collections::replaced_table#s16.precondition.1@ := by
  iterate 25 intro
  intro keep
  iterate 13 intro
  intro selected
  intros
  exact keep (by omega)

theorem branch1Chain2Valid : @collections::replaced_table#s16.precondition.2@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.1.2

theorem branch1Chain2Hash : @collections::replaced_table#s16.precondition.3@ := by
  iterate 17 intro
  intro hash
  iterate 21 intro
  intro selected
  intros
  rw [hash, selected]
  decide

theorem branch1Chain3Unchanged : @collections::replaced_table#s17.precondition.1@ := by
  iterate 26 intro
  intro keep
  iterate 12 intro
  intro selected
  intros
  exact keep (by omega)

theorem branch1Chain3Valid : @collections::replaced_table#s17.precondition.2@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.2

theorem branch1Chain3Hash : @collections::replaced_table#s17.precondition.3@ := by
  iterate 17 intro
  intro hash
  iterate 21 intro
  intro selected
  intros
  rw [hash, selected]
  decide

theorem validAfter1 : @collections::replaced_table#s18.assert.1@ := by
  iterate 18 intro
  intro entry
  iterate 20 intro
  intro selected chain0 _ chain1 _ _ chain2 _ chain3 _
  rw [selected] at entry
  rw [← entry.2] at chain1
  exact ⟨⟨⟨chain0, chain1⟩, chain2⟩, chain3⟩

theorem viewAfter1 : @collections::replaced_table#s19.assert.1@ := by
  iterate 18 intro
  intro entry oldKey _ newValue
  iterate 5 intro
  intro map0 _ map1 _ map2 _ map3 _ map4 _ oldView _
  intro selected _ fold0 _ _ fold1 _ fold2 _ fold3 _
  rw [oldView]
  unfold sf_0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577
  rw [selected] at entry oldKey newValue
  have changed := fold1 entry.1.2
  rw [oldKey, newValue] at changed
  rw [entry.2]
  rw [← map0, fold0, ← map1, changed, ← map2, fold2, ← map3, fold3, ← map4]

run_cmd do
  checkNativeProofAxioms ``branch1Chain0Unchanged
  checkNativeProofAxioms ``branch1Chain0Valid
  checkNativeProofAxioms ``branch1Chain1Index
  checkNativeProofAxioms ``branch1Chain1Update
  checkNativeProofAxioms ``branch1Chain1Key
  checkNativeProofAxioms ``branch1Chain1Count
  checkNativeProofAxioms ``branch1Chain1Valid
  checkNativeProofAxioms ``branch1Chain2Unchanged
  checkNativeProofAxioms ``branch1Chain2Valid
  checkNativeProofAxioms ``branch1Chain2Hash
  checkNativeProofAxioms ``branch1Chain3Unchanged
  checkNativeProofAxioms ``branch1Chain3Valid
  checkNativeProofAxioms ``branch1Chain3Hash
  checkNativeProofAxioms ``validAfter1
  checkNativeProofAxioms ``viewAfter1

-- Selected bucket 2.
theorem branch2Chain0Unchanged : @collections::replaced_table#s21.precondition.1@ := by
  iterate 23 intro
  intro keep
  iterate 16 intro
  intro selected
  exact keep (by omega)

theorem branch2Chain0Valid : @collections::replaced_table#s21.precondition.2@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.1.1.1

theorem branch2Chain1Unchanged : @collections::replaced_table#s22.precondition.1@ := by
  iterate 24 intro
  intro keep
  iterate 15 intro
  intro selected _ _
  exact keep (by omega)

theorem branch2Chain1Valid : @collections::replaced_table#s22.precondition.2@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.1.1.2

theorem branch2Chain2Index : @collections::replaced_table#s23.precondition.1@ := by
  iterate 18 intro
  intro entry
  iterate 21 intro
  intro selected _ _ _ _
  rw [selected] at entry
  exact entry

theorem branch2Chain2Update : @collections::replaced_table#s23.precondition.2@ := by
  iterate 22 intro
  intro update
  iterate 17 intro
  intro selected _ _ _ _
  rw [← selected]
  exact update

theorem branch2Chain2Key : @collections::replaced_table#s23.precondition.3@ := by
  iterate 19 intro
  intro oldKey newKey
  iterate 19 intro
  intro selected _ _ _ _
  rw [← selected]
  exact newKey.trans oldKey.symm

theorem branch2Chain2Count : @collections::replaced_table#s23.precondition.4@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem branch2Chain2Valid : @collections::replaced_table#s23.precondition.5@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.1.2

theorem branch2Chain3Unchanged : @collections::replaced_table#s24.precondition.1@ := by
  iterate 26 intro
  intro keep
  iterate 13 intro
  intro selected
  intros
  exact keep (by omega)

theorem branch2Chain3Valid : @collections::replaced_table#s24.precondition.2@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.2

theorem branch2Chain3Hash : @collections::replaced_table#s24.precondition.3@ := by
  iterate 17 intro
  intro hash
  iterate 22 intro
  intro selected
  intros
  rw [hash, selected]
  decide

theorem validAfter2 : @collections::replaced_table#s25.assert.1@ := by
  iterate 18 intro
  intro entry
  iterate 21 intro
  intro selected chain0 _ chain1 _ chain2 _ _ chain3 _
  rw [selected] at entry
  rw [← entry.2] at chain2
  exact ⟨⟨⟨chain0, chain1⟩, chain2⟩, chain3⟩

theorem viewAfter2 : @collections::replaced_table#s26.assert.1@ := by
  iterate 18 intro
  intro entry oldKey _ newValue
  iterate 5 intro
  intro map0 _ map1 _ map2 _ map3 _ map4 _ oldView _
  intro _ selected _ fold0 _ fold1 _ _ fold2 _ fold3 _
  rw [oldView]
  unfold sf_0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577
  rw [selected] at entry oldKey newValue
  have changed := fold2 entry.1.2
  rw [oldKey, newValue] at changed
  rw [entry.2]
  rw [← map0, fold0, ← map1, fold1, ← map2, changed, ← map3, fold3, ← map4]

run_cmd do
  checkNativeProofAxioms ``branch2Chain0Unchanged
  checkNativeProofAxioms ``branch2Chain0Valid
  checkNativeProofAxioms ``branch2Chain1Unchanged
  checkNativeProofAxioms ``branch2Chain1Valid
  checkNativeProofAxioms ``branch2Chain2Index
  checkNativeProofAxioms ``branch2Chain2Update
  checkNativeProofAxioms ``branch2Chain2Key
  checkNativeProofAxioms ``branch2Chain2Count
  checkNativeProofAxioms ``branch2Chain2Valid
  checkNativeProofAxioms ``branch2Chain3Unchanged
  checkNativeProofAxioms ``branch2Chain3Valid
  checkNativeProofAxioms ``branch2Chain3Hash
  checkNativeProofAxioms ``validAfter2
  checkNativeProofAxioms ``viewAfter2

-- Selected bucket 3.
theorem lastBucket : @collections::replaced_table#s27.assert.1@ := by
  intros
  omega

theorem branch3Chain0Unchanged : @collections::replaced_table#s28.precondition.1@ := by
  iterate 23 intro
  intro keep
  iterate 17 intro
  intro selected
  exact keep (by omega)

theorem branch3Chain0Valid : @collections::replaced_table#s28.precondition.2@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.1.1.1

theorem branch3Chain1Unchanged : @collections::replaced_table#s29.precondition.1@ := by
  iterate 24 intro
  intro keep
  iterate 16 intro
  intro selected _ _
  exact keep (by omega)

theorem branch3Chain1Valid : @collections::replaced_table#s29.precondition.2@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.1.1.2

theorem branch3Chain2Unchanged : @collections::replaced_table#s30.precondition.1@ := by
  iterate 25 intro
  intro keep
  iterate 15 intro
  intro selected _ _ _ _
  exact keep (by omega)

theorem branch3Chain2Valid : @collections::replaced_table#s30.precondition.2@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.1.2

theorem branch3Chain3Index : @collections::replaced_table#s31.precondition.1@ := by
  iterate 18 intro
  intro entry
  iterate 22 intro
  intro selected
  intros
  rw [selected] at entry
  exact entry

theorem branch3Chain3Update : @collections::replaced_table#s31.precondition.2@ := by
  iterate 22 intro
  intro update
  iterate 18 intro
  intro selected
  intros
  rw [← selected]
  exact update

theorem branch3Chain3Key : @collections::replaced_table#s31.precondition.3@ := by
  iterate 19 intro
  intro oldKey newKey
  iterate 20 intro
  intro selected
  intros
  rw [← selected]
  exact newKey.trans oldKey.symm

theorem branch3Chain3Count : @collections::replaced_table#s31.precondition.4@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem branch3Chain3Valid : @collections::replaced_table#s31.precondition.5@ := by
  iterate 15 intro
  intro valid
  intros
  exact valid.2

theorem validAfter3 : @collections::replaced_table#s32.assert.1@ := by
  iterate 18 intro
  intro entry
  iterate 22 intro
  intro selected chain0 _ chain1 _ chain2 _ chain3 _ _
  rw [selected] at entry
  rw [← entry.2] at chain3
  exact ⟨⟨⟨chain0, chain1⟩, chain2⟩, chain3⟩

theorem viewAfter3 : @collections::replaced_table#s33.assert.1@ := by
  iterate 18 intro
  intro entry oldKey _ newValue
  iterate 5 intro
  intro map0 _ map1 _ map2 _ map3 _ map4 _ oldView _
  intro _ _ selected _ fold0 _ fold1 _ fold2 _ _ fold3 _
  rw [oldView]
  unfold sf_0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577
  rw [selected] at entry oldKey newValue
  have changed := fold3 entry.1.2
  rw [oldKey, newValue] at changed
  rw [entry.2]
  rw [← map0, fold0, ← map1, fold1, ← map2, fold2, ← map3, changed, ← map4]

run_cmd do
  checkNativeProofAxioms ``lastBucket
  checkNativeProofAxioms ``branch3Chain0Unchanged
  checkNativeProofAxioms ``branch3Chain0Valid
  checkNativeProofAxioms ``branch3Chain1Unchanged
  checkNativeProofAxioms ``branch3Chain1Valid
  checkNativeProofAxioms ``branch3Chain2Unchanged
  checkNativeProofAxioms ``branch3Chain2Valid
  checkNativeProofAxioms ``branch3Chain3Index
  checkNativeProofAxioms ``branch3Chain3Update
  checkNativeProofAxioms ``branch3Chain3Key
  checkNativeProofAxioms ``branch3Chain3Count
  checkNativeProofAxioms ``branch3Chain3Valid
  checkNativeProofAxioms ``validAfter3
  checkNativeProofAxioms ``viewAfter3

end NativeProof.CollectionTableReplace
