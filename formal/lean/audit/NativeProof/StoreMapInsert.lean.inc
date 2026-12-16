-- Follow the source calls in try_insert. The original postconditions
-- on both return paths are checked separately in StoreReturns.
namespace NativeProof.StoreMapInsert
open Makoto.Seq Makoto.V2

theorem bucketIndex : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s2.bounds.1@ := by
  intros
  omega

theorem hitValid : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s5.precondition.1@ := by
  intros
  assumption

theorem hitBucket : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s5.precondition.2@ := by
  iterate 15 intro
  intro hash tmp bucket bounds
  intros
  rw [bucket, tmp] at bounds ⊢
  exact ⟨⟨bounds.1, hash.1⟩, hash.2.symm⟩

theorem hitEntry : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s5.precondition.3@ := by
  iterate 19 intro
  intro searched _ _ _ found result _ hit range
  cases result
  cases hit
  rw [searched] at found
  exact ⟨⟨range.1, found.1⟩, found.2⟩

theorem hitIndex : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s6.bounds.1@ := by
  intros
  omega

theorem replaceBucket : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s7.precondition.1@ := by
  intros
  omega

theorem replaceEntry : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s7.precondition.2@ := by
  iterate 20 intro
  intro searched _ _ _ found result _ hit _ _ selected
  intros
  cases result
  cases hit
  rw [searched] at found
  rw [selected]
  exact found.1

run_cmd do
  checkNativeProofAxioms ``bucketIndex
  checkNativeProofAxioms ``hitValid
  checkNativeProofAxioms ``hitBucket
  checkNativeProofAxioms ``hitEntry
  checkNativeProofAxioms ``hitIndex
  checkNativeProofAxioms ``replaceBucket
  checkNativeProofAxioms ``replaceEntry

-- Replacement writes a single entry in the selected bucket. Retain its
-- length and key, read back the new value and frame the other buckets.
theorem replacedValid : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s9.precondition.1@ := by
  intros
  assumption

theorem replacedBucket : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s9.precondition.2@ := by
  intros
  omega

theorem replacedHash : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s9.precondition.3@ := by
  iterate 21 intro
  intro hash tmp bucket
  intros
  rw [bucket, tmp]
  exact hash.2.symm

theorem replacedSize : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s9.precondition.4@ := by
  iterate 25 intro
  intro searched _ _ _ found result _ hit range _ selected
  iterate 5 intro
  intro size _ _ _ written _ _ _ _ afterEq
  intros
  cases result
  cases hit
  rw [searched] at found
  simp only [afterEq, selected, list_set, written]
  rw [selected] at size
  exact ⟨⟨range.1, found.1⟩, size⟩

theorem priorKey : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s9.precondition.5@ := by
  iterate 25 intro
  intro searched _ _ _ found result _ hit
  intros
  cases result
  cases hit
  rw [searched] at found
  exact found.2

theorem replacedKey : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s9.precondition.6@ := by
  iterate 25 intro
  intro searched _ _ _ found result _ hit _ _ selected
  iterate 6 intro
  intro sameKey _ _ written _ _ _ _ afterEq
  intros
  cases result
  cases hit
  rw [searched] at found
  simp only [afterEq, selected, list_set, written]
  rw [selected] at sameKey
  exact sameKey.trans found.2

theorem replacedValue : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s9.precondition.7@ := by
  iterate 35 intro
  intro selected
  iterate 7 intro
  intro sameValue _ written _ _ _ _ afterEq
  intros
  simp only [afterEq, selected, list_set, written]
  exact sameValue

theorem replacedChain : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s9.precondition.8@ := by
  iterate 35 intro
  intro selected
  iterate 8 intro
  intro chain written _ _ _ _ afterEq
  intros
  simp only [afterEq, selected, list_set, written]
  rw [selected] at chain
  exact chain

theorem replaceOther0 : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s9.precondition.9@ := by
  iterate 35 intro
  intro selected
  iterate 10 intro
  intro other _ _ _ afterEq
  intros
  rw [afterEq, selected]
  exact other (by assumption)

theorem replaceOther1 : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s9.precondition.10@ := by
  iterate 35 intro
  intro selected
  iterate 11 intro
  intro other _ _ afterEq
  intros
  rw [afterEq, selected]
  exact other (by assumption)

theorem replaceOther2 : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s9.precondition.11@ := by
  iterate 35 intro
  intro selected
  iterate 12 intro
  intro other _ afterEq
  intros
  rw [afterEq, selected]
  exact other (by assumption)

theorem replaceOther3 : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s9.precondition.12@ := by
  iterate 35 intro
  intro selected
  iterate 13 intro
  intro other afterEq
  intros
  rw [afterEq, selected]
  exact other (by assumption)

run_cmd do
  checkNativeProofAxioms ``replacedValid
  checkNativeProofAxioms ``replacedBucket
  checkNativeProofAxioms ``replacedHash
  checkNativeProofAxioms ``replacedSize
  checkNativeProofAxioms ``priorKey
  checkNativeProofAxioms ``replacedKey
  checkNativeProofAxioms ``replacedValue
  checkNativeProofAxioms ``replacedChain
  checkNativeProofAxioms ``replaceOther0
  checkNativeProofAxioms ``replaceOther1
  checkNativeProofAxioms ``replaceOther2
  checkNativeProofAxioms ``replaceOther3

-- A miss establishes absence in the selected chain before growth.
theorem missValid : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s14.precondition.1@ := by
  intros
  assumption

theorem missBucket : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s14.precondition.2@ := by
  iterate 14 intro
  intro hash tmp bucket bounds
  intros
  rw [bucket, tmp] at bounds ⊢
  exact ⟨⟨bounds.1, hash.1⟩, hash.2.symm⟩

theorem missAbsent : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s14.precondition.3@ := by
  iterate 18 intro
  intro searched _ _ _ found result miss
  rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at miss
  cases result
  cases miss
  rw [searched] at found
  exact found

theorem missIndex : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s15.bounds.1@ := by
  intros
  omega

theorem appendBucket : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s17.precondition.1@ := by
  intros
  omega

theorem appendBefore : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s17.precondition.2@ := by
  iterate 28 intro
  intro selected
  intros
  rw [selected]

run_cmd do
  checkNativeProofAxioms ``missValid
  checkNativeProofAxioms ``missBucket
  checkNativeProofAxioms ``missAbsent
  checkNativeProofAxioms ``missIndex
  checkNativeProofAxioms ``appendBucket
  checkNativeProofAxioms ``appendBefore

-- When reservation fails, equality is required even at the selected bucket.
theorem failureValid : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s21.precondition.1@ := by
  intros
  assumption

theorem failureBucket0 : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s21.precondition.2@ := by
  iterate 34 intro
  intro selected
  iterate 12 intro
  intro unchanged _ _ _ afterEq result flag neg failed
  rw [afterEq, selected]
  rw [neg, flag, result, Bool.not_eq_true'] at failed
  exact (unchanged (by simp [failed])).symm

theorem failureBucket1 : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s21.precondition.3@ := by
  iterate 34 intro
  intro selected
  iterate 13 intro
  intro unchanged _ _ afterEq result flag neg failed
  rw [afterEq, selected]
  rw [neg, flag, result, Bool.not_eq_true'] at failed
  exact (unchanged (by simp [failed])).symm

theorem failureBucket2 : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s21.precondition.4@ := by
  iterate 34 intro
  intro selected
  iterate 14 intro
  intro unchanged _ afterEq result flag neg failed
  rw [afterEq, selected]
  rw [neg, flag, result, Bool.not_eq_true'] at failed
  exact (unchanged (by simp [failed])).symm

theorem failureBucket3 : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s21.precondition.5@ := by
  iterate 34 intro
  intro selected
  iterate 15 intro
  intro unchanged afterEq result flag neg failed
  rw [afterEq, selected]
  rw [neg, flag, result, Bool.not_eq_true'] at failed
  exact (unchanged (by simp [failed])).symm

run_cmd do
  checkNativeProofAxioms ``failureValid
  checkNativeProofAxioms ``failureBucket0
  checkNativeProofAxioms ``failureBucket1
  checkNativeProofAxioms ``failureBucket2
  checkNativeProofAxioms ``failureBucket3

-- Success adds exactly one entry, retaining all other buckets.
theorem pushedValid : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s25.precondition.1@ := by
  intros
  assumption

theorem pushedBucket : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s25.precondition.2@ := by
  intros
  omega

theorem pushedHash : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s25.precondition.3@ := by
  iterate 22 intro
  intro hash tmp bucket
  intros
  rw [bucket, tmp]
  exact hash.2.symm

theorem pushedAbsent : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s25.precondition.4@ := by
  iterate 26 intro
  intro searched _ _ _ found result miss
  intros
  rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at miss
  cases result
  cases miss
  rw [searched] at found
  exact found

theorem pushedEntry : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s25.precondition.5@ := by
  iterate 34 intro
  intro selected _ _ pair _ _ pushEq written
  iterate 9 intro
  intro afterEq result flag neg ok
  rw [neg, flag, result, Bool.not_eq_false'] at ok
  simp only [afterEq, selected, list_set, written]
  rw [selected, pair] at pushEq
  exact pushEq ok

theorem pushOther0 : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s25.precondition.6@ := by
  iterate 34 intro
  intro selected
  iterate 7 intro
  intro other
  iterate 8 intro
  intro afterEq
  intros
  rw [afterEq, selected]
  exact other (by assumption)

theorem pushOther1 : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s25.precondition.7@ := by
  iterate 34 intro
  intro selected
  iterate 8 intro
  intro other
  iterate 7 intro
  intro afterEq
  intros
  rw [afterEq, selected]
  exact other (by assumption)

theorem pushOther2 : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s25.precondition.8@ := by
  iterate 34 intro
  intro selected
  iterate 9 intro
  intro other
  iterate 6 intro
  intro afterEq
  intros
  rw [afterEq, selected]
  exact other (by assumption)

theorem pushOther3 : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s25.precondition.9@ := by
  iterate 34 intro
  intro selected
  iterate 10 intro
  intro other
  iterate 5 intro
  intro afterEq
  intros
  rw [afterEq, selected]
  exact other (by assumption)

run_cmd do
  checkNativeProofAxioms ``pushedValid
  checkNativeProofAxioms ``pushedBucket
  checkNativeProofAxioms ``pushedHash
  checkNativeProofAxioms ``pushedAbsent
  checkNativeProofAxioms ``pushedEntry
  checkNativeProofAxioms ``pushOther0
  checkNativeProofAxioms ``pushOther1
  checkNativeProofAxioms ``pushOther2
  checkNativeProofAxioms ``pushOther3

end NativeProof.StoreMapInsert
