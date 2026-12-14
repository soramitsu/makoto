-- Insertion extends the selected chain. Earlier folds preserve the
-- old map. Each later fold carries the new binding through unchanged.
namespace NativeProof.CollectionTablePush
open Makoto.Seq MakotoPkg.m_collections

theorem originalView : @collections::pushed_table#s5.assert.1@ := by
  iterate 21 intro
  intro map0 _ map1 _ map2 _ map3 _ map4 _
  rw [map4, map3, map2, map1, map0]
  rfl

run_cmd do
  checkNativeProofAxioms ``originalView

-- Selected bucket 0.
theorem branch0Chain0Append : @collections::pushed_table#s7.precondition.1@ := by
  iterate 16 intro
  intro appendEq
  iterate 15 intro
  intro selected
  rw [← selected]
  exact appendEq

theorem branch0Chain0Valid : @collections::pushed_table#s7.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.1.1.1

theorem branch0Chain0Hash : @collections::pushed_table#s7.precondition.3@ := by
  iterate 14 intro
  intro hash
  iterate 17 intro
  intro selected
  exact hash.trans selected

theorem branch0Chain0Absent : @collections::pushed_table#s7.precondition.4@ := by
  iterate 15 intro
  intro absent
  iterate 16 intro
  intro selected
  rw [← selected]
  exact absent

theorem branch0Chain1Unchanged : @collections::pushed_table#s8.precondition.1@ := by
  iterate 18 intro
  intro keep
  iterate 13 intro
  intro selected _ _
  exact keep (by omega)

theorem branch0Chain1Valid : @collections::pushed_table#s8.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.1.1.2

theorem branch0Chain1Hash : @collections::pushed_table#s8.precondition.3@ := by
  iterate 14 intro
  intro hash
  iterate 17 intro
  intro selected _ _
  rw [hash, selected]
  decide

theorem branch0Chain2Unchanged : @collections::pushed_table#s9.precondition.1@ := by
  iterate 19 intro
  intro keep
  iterate 12 intro
  intro selected _ _ _ _
  exact keep (by omega)

theorem branch0Chain2Valid : @collections::pushed_table#s9.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.1.2

theorem branch0Chain2Hash : @collections::pushed_table#s9.precondition.3@ := by
  iterate 14 intro
  intro hash
  iterate 17 intro
  intro selected _ _ _ _
  rw [hash, selected]
  decide

theorem branch0Chain3Unchanged : @collections::pushed_table#s10.precondition.1@ := by
  iterate 20 intro
  intro keep
  iterate 11 intro
  intro selected
  intros
  exact keep (by omega)

theorem branch0Chain3Valid : @collections::pushed_table#s10.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.2

theorem branch0Chain3Hash : @collections::pushed_table#s10.precondition.3@ := by
  iterate 14 intro
  intro hash
  iterate 17 intro
  intro selected
  intros
  rw [hash, selected]
  decide

theorem validAfter0 : @collections::pushed_table#s11.assert.1@ := by
  iterate 33 intro
  intro chain0 _ chain1 _ chain2 _ chain3 _
  exact ⟨⟨⟨chain0, chain1⟩, chain2⟩, chain3⟩

theorem viewAfter0 : @collections::pushed_table#s12.assert.1@ := by
  iterate 21 intro
  intro map0 _ map1 _ map2 _ map3 _ map4 _ oldView _
  intro _ fold0 _ fold1 _ fold2 _ fold3 _
  rw [oldView]
  unfold sf_0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577
  rw [← map0, fold0, ← map1, fold1, ← map2, fold2, ← map3, fold3, ← map4]

run_cmd do
  checkNativeProofAxioms ``branch0Chain0Append
  checkNativeProofAxioms ``branch0Chain0Valid
  checkNativeProofAxioms ``branch0Chain0Hash
  checkNativeProofAxioms ``branch0Chain0Absent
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
theorem branch1Chain0Unchanged : @collections::pushed_table#s14.precondition.1@ := by
  iterate 17 intro
  intro keep
  iterate 15 intro
  intro selected
  exact keep (by omega)

theorem branch1Chain0Valid : @collections::pushed_table#s14.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.1.1.1

theorem branch1Chain1Append : @collections::pushed_table#s15.precondition.1@ := by
  iterate 16 intro
  intro appendEq
  iterate 16 intro
  intro selected _ _
  rw [← selected]
  exact appendEq

theorem branch1Chain1Valid : @collections::pushed_table#s15.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.1.1.2

theorem branch1Chain1Hash : @collections::pushed_table#s15.precondition.3@ := by
  iterate 14 intro
  intro hash
  iterate 18 intro
  intro selected _ _
  exact hash.trans selected

theorem branch1Chain1Absent : @collections::pushed_table#s15.precondition.4@ := by
  iterate 15 intro
  intro absent
  iterate 17 intro
  intro selected _ _
  rw [← selected]
  exact absent

theorem branch1Chain2Unchanged : @collections::pushed_table#s16.precondition.1@ := by
  iterate 19 intro
  intro keep
  iterate 13 intro
  intro selected _ _ _ _
  exact keep (by omega)

theorem branch1Chain2Valid : @collections::pushed_table#s16.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.1.2

theorem branch1Chain2Hash : @collections::pushed_table#s16.precondition.3@ := by
  iterate 14 intro
  intro hash
  iterate 18 intro
  intro selected _ _ _ _
  rw [hash, selected]
  decide

theorem branch1Chain3Unchanged : @collections::pushed_table#s17.precondition.1@ := by
  iterate 20 intro
  intro keep
  iterate 12 intro
  intro selected
  intros
  exact keep (by omega)

theorem branch1Chain3Valid : @collections::pushed_table#s17.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.2

theorem branch1Chain3Hash : @collections::pushed_table#s17.precondition.3@ := by
  iterate 14 intro
  intro hash
  iterate 18 intro
  intro selected
  intros
  rw [hash, selected]
  decide

theorem validAfter1 : @collections::pushed_table#s18.assert.1@ := by
  iterate 34 intro
  intro chain0 _ chain1 _ chain2 _ chain3 _
  exact ⟨⟨⟨chain0, chain1⟩, chain2⟩, chain3⟩

theorem viewAfter1 : @collections::pushed_table#s19.assert.1@ := by
  iterate 21 intro
  intro map0 _ map1 _ map2 _ map3 _ map4 _ oldView _
  intro _ _ fold0 _ fold1 _ fold2 _ fold3 _
  rw [oldView]
  unfold sf_0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577
  rw [← map0, fold0, ← map1, fold1, ← map2, fold2, ← map3, fold3, ← map4]

run_cmd do
  checkNativeProofAxioms ``branch1Chain0Unchanged
  checkNativeProofAxioms ``branch1Chain0Valid
  checkNativeProofAxioms ``branch1Chain1Append
  checkNativeProofAxioms ``branch1Chain1Valid
  checkNativeProofAxioms ``branch1Chain1Hash
  checkNativeProofAxioms ``branch1Chain1Absent
  checkNativeProofAxioms ``branch1Chain2Unchanged
  checkNativeProofAxioms ``branch1Chain2Valid
  checkNativeProofAxioms ``branch1Chain2Hash
  checkNativeProofAxioms ``branch1Chain3Unchanged
  checkNativeProofAxioms ``branch1Chain3Valid
  checkNativeProofAxioms ``branch1Chain3Hash
  checkNativeProofAxioms ``validAfter1
  checkNativeProofAxioms ``viewAfter1

-- Selected bucket 2.
theorem branch2Chain0Unchanged : @collections::pushed_table#s21.precondition.1@ := by
  iterate 17 intro
  intro keep
  iterate 16 intro
  intro selected
  exact keep (by omega)

theorem branch2Chain0Valid : @collections::pushed_table#s21.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.1.1.1

theorem branch2Chain1Unchanged : @collections::pushed_table#s22.precondition.1@ := by
  iterate 18 intro
  intro keep
  iterate 15 intro
  intro selected _ _
  exact keep (by omega)

theorem branch2Chain1Valid : @collections::pushed_table#s22.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.1.1.2

theorem branch2Chain2Append : @collections::pushed_table#s23.precondition.1@ := by
  iterate 16 intro
  intro appendEq
  iterate 17 intro
  intro selected _ _ _ _
  rw [← selected]
  exact appendEq

theorem branch2Chain2Valid : @collections::pushed_table#s23.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.1.2

theorem branch2Chain2Hash : @collections::pushed_table#s23.precondition.3@ := by
  iterate 14 intro
  intro hash
  iterate 19 intro
  intro selected _ _ _ _
  exact hash.trans selected

theorem branch2Chain2Absent : @collections::pushed_table#s23.precondition.4@ := by
  iterate 15 intro
  intro absent
  iterate 18 intro
  intro selected _ _ _ _
  rw [← selected]
  exact absent

theorem branch2Chain3Unchanged : @collections::pushed_table#s24.precondition.1@ := by
  iterate 20 intro
  intro keep
  iterate 13 intro
  intro selected
  intros
  exact keep (by omega)

theorem branch2Chain3Valid : @collections::pushed_table#s24.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.2

theorem branch2Chain3Hash : @collections::pushed_table#s24.precondition.3@ := by
  iterate 14 intro
  intro hash
  iterate 19 intro
  intro selected
  intros
  rw [hash, selected]
  decide

theorem validAfter2 : @collections::pushed_table#s25.assert.1@ := by
  iterate 35 intro
  intro chain0 _ chain1 _ chain2 _ chain3 _
  exact ⟨⟨⟨chain0, chain1⟩, chain2⟩, chain3⟩

theorem viewAfter2 : @collections::pushed_table#s26.assert.1@ := by
  iterate 21 intro
  intro map0 _ map1 _ map2 _ map3 _ map4 _ oldView _
  intro _ _ _ fold0 _ fold1 _ fold2 _ fold3 _
  rw [oldView]
  unfold sf_0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577
  rw [← map0, fold0, ← map1, fold1, ← map2, fold2, ← map3, fold3, ← map4]

run_cmd do
  checkNativeProofAxioms ``branch2Chain0Unchanged
  checkNativeProofAxioms ``branch2Chain0Valid
  checkNativeProofAxioms ``branch2Chain1Unchanged
  checkNativeProofAxioms ``branch2Chain1Valid
  checkNativeProofAxioms ``branch2Chain2Append
  checkNativeProofAxioms ``branch2Chain2Valid
  checkNativeProofAxioms ``branch2Chain2Hash
  checkNativeProofAxioms ``branch2Chain2Absent
  checkNativeProofAxioms ``branch2Chain3Unchanged
  checkNativeProofAxioms ``branch2Chain3Valid
  checkNativeProofAxioms ``branch2Chain3Hash
  checkNativeProofAxioms ``validAfter2
  checkNativeProofAxioms ``viewAfter2

-- Selected bucket 3.
theorem lastBucket : @collections::pushed_table#s27.assert.1@ := by
  intros
  omega

theorem branch3Chain0Unchanged : @collections::pushed_table#s28.precondition.1@ := by
  iterate 17 intro
  intro keep
  iterate 17 intro
  intro selected
  exact keep (by omega)

theorem branch3Chain0Valid : @collections::pushed_table#s28.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.1.1.1

theorem branch3Chain1Unchanged : @collections::pushed_table#s29.precondition.1@ := by
  iterate 18 intro
  intro keep
  iterate 16 intro
  intro selected _ _
  exact keep (by omega)

theorem branch3Chain1Valid : @collections::pushed_table#s29.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.1.1.2

theorem branch3Chain2Unchanged : @collections::pushed_table#s30.precondition.1@ := by
  iterate 19 intro
  intro keep
  iterate 15 intro
  intro selected _ _ _ _
  exact keep (by omega)

theorem branch3Chain2Valid : @collections::pushed_table#s30.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.1.2

theorem branch3Chain3Append : @collections::pushed_table#s31.precondition.1@ := by
  iterate 16 intro
  intro appendEq
  iterate 18 intro
  intro selected
  intros
  rw [← selected]
  exact appendEq

theorem branch3Chain3Valid : @collections::pushed_table#s31.precondition.2@ := by
  iterate 12 intro
  intro valid
  intros
  exact valid.2

theorem branch3Chain3Hash : @collections::pushed_table#s31.precondition.3@ := by
  iterate 14 intro
  intro hash
  iterate 20 intro
  intro selected
  intros
  exact hash.trans selected

theorem branch3Chain3Absent : @collections::pushed_table#s31.precondition.4@ := by
  iterate 15 intro
  intro absent
  iterate 19 intro
  intro selected
  intros
  rw [← selected]
  exact absent

theorem validAfter3 : @collections::pushed_table#s32.assert.1@ := by
  iterate 36 intro
  intro chain0 _ chain1 _ chain2 _ chain3 _
  exact ⟨⟨⟨chain0, chain1⟩, chain2⟩, chain3⟩

theorem viewAfter3 : @collections::pushed_table#s33.assert.1@ := by
  iterate 21 intro
  intro map0 _ map1 _ map2 _ map3 _ map4 _ oldView
  iterate 5 intro
  intro fold0 _ fold1 _ fold2 _ fold3 _
  rw [oldView]
  unfold sf_0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577
  rw [← map0, fold0, ← map1, fold1, ← map2, fold2, ← map3, fold3, ← map4]

run_cmd do
  checkNativeProofAxioms ``lastBucket
  checkNativeProofAxioms ``branch3Chain0Unchanged
  checkNativeProofAxioms ``branch3Chain0Valid
  checkNativeProofAxioms ``branch3Chain1Unchanged
  checkNativeProofAxioms ``branch3Chain1Valid
  checkNativeProofAxioms ``branch3Chain2Unchanged
  checkNativeProofAxioms ``branch3Chain2Valid
  checkNativeProofAxioms ``branch3Chain3Append
  checkNativeProofAxioms ``branch3Chain3Valid
  checkNativeProofAxioms ``branch3Chain3Hash
  checkNativeProofAxioms ``branch3Chain3Absent
  checkNativeProofAxioms ``validAfter3
  checkNativeProofAxioms ``viewAfter3

end NativeProof.CollectionTablePush
