-- Follow the bucket and the chain index from find to both reads of the
-- stored vector. Only the branch that reserved the required room extends it.
namespace NativeProof.StoreMapGet

theorem searchBucket : @collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s2.bounds.1@ := by
  iterate 5 intro
  intro shape _ _ _ hash read bucket _
  rw [bucket, read, shape.1]
  exact hash.1

theorem hitValid : @collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s5.precondition.1@ := by
  intros
  assumption

theorem hitBucket : @collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s5.precondition.2@ := by
  iterate 12 intro
  intro range hash read bucket
  iterate 10 intro
  rw [bucket, read]
  exact ⟨⟨range.1, hash.1⟩, hash.2.symm⟩

theorem hitEntry : @collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s5.precondition.3@ := by
  iterate 17 intro
  intro index _ _ _ found read _ hit bounds
  cases read
  cases hit
  rw [index] at found
  exact ⟨⟨bounds.1, found.1⟩, found.2⟩

theorem lengthBucket : @collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s8.bounds.1@ := by
  iterate 20 intro
  intro index _ inBounds
  intros
  rw [index] at inBounds
  exact inBounds

theorem lengthEntry : @collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s9.bounds.1@ := by
  iterate 21 intro
  intro index _ _ _ found read _ hit
  iterate 8 intro
  intro bucket _ _
  cases read
  cases hit
  rw [index] at found
  rw [bucket]
  exact found.1

theorem copyBucket : @collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s19.bounds.1@ := by
  iterate 29 intro
  intro index _ inBounds
  intros
  rw [index] at inBounds
  exact inBounds

theorem copyEntry : @collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s20.bounds.1@ := by
  iterate 46 intro
  intro bucket _ _ index _ inBounds
  iterate 11 intro
  intro copyBucketIndex _ _
  rw [index, bucket] at inBounds
  rw [copyBucketIndex]
  exact inBounds

theorem copyCapacity : @collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s21.precondition.1@ := by
  iterate 47 intro
  intro bucket _ _ index _ _ length _ _ preserved reserve _
  intro updated read room test passed
  intro copyBucketIndex _ _ copyIndex _ _
  simp [test, room, read] at passed
  have fits := reserve passed
  rw [length, index, bucket] at fits
  rw [updated, preserved, copyIndex, copyBucketIndex]
  exact fits

theorem missValid : @collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s25.precondition.1@ := by
  intros
  assumption

theorem missBucket : @collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s25.precondition.2@ := by
  iterate 11 intro
  intro range hash read bucket
  iterate 8 intro
  rw [bucket, read]
  exact ⟨⟨range.1, hash.1⟩, hash.2.symm⟩

theorem missingEntry : @collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s25.precondition.3@ := by
  iterate 16 intro
  intro index _ _ _ found read miss
  rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at miss
  cases read
  cases miss
  rw [index] at found
  exact found

run_cmd do
  checkNativeProofAxioms ``searchBucket
  checkNativeProofAxioms ``hitValid
  checkNativeProofAxioms ``hitBucket
  checkNativeProofAxioms ``hitEntry
  checkNativeProofAxioms ``lengthBucket
  checkNativeProofAxioms ``lengthEntry
  checkNativeProofAxioms ``copyBucket
  checkNativeProofAxioms ``copyEntry
  checkNativeProofAxioms ``copyCapacity
  checkNativeProofAxioms ``missValid
  checkNativeProofAxioms ``missBucket
  checkNativeProofAxioms ``missingEntry

end NativeProof.StoreMapGet
