-- The executable loops carry an iteration index and a separate local
-- copy from before the increment. The byte and entry reads use that copy.
namespace NativeProof.CollectionSearch
open Makoto.Seq MakotoPkg.m_string MakotoPkg.m_collections

private theorem entered {guard : Bool} {i limit : Int}
    (test : guard = decide (i < limit)) (yes : guard = true) : i < limit :=
  of_decide_eq_true (test.symm.trans yes)

private theorem exhausted {guard : Bool} {i limit : Int}
    (test : guard = decide (i < limit)) (no : guard = false) (bound : i ≤ limit) :
    i = limit := by
  have endLoop := of_decide_eq_false (test.symm.trans no)
  omega

-- Bucket selection. Use the emitted recurrence only on well-formed
-- prefixes, deriving the next hash from the byte returned at the old index.
private theorem firstHash (s : List Int)
    (bs : ∀ i : Int, 0 ≤ i → i < len s → 0 ≤ get s i ∧ get s i ≤ 255) :
    sf_hash_prefix s 0 = 0 := by
  rw [sf_hash_prefix, dif_pos ⟨bs, Int.le_refl _, len_nonneg _⟩, dif_pos rfl]

private theorem nextHash (s : List Int) (i : Int)
    (bs : ∀ k : Int, 0 ≤ k → k < len s → 0 ≤ get s k ∧ get s k ≤ 255)
    (lo : 0 ≤ i) (hi : i < len s) :
    sf_hash_prefix s (i + 1) = (sf_hash_prefix s i * 3 + get s i) % 4 := by
  rw [sf_hash_prefix, dif_pos ⟨bs, by omega, by omega⟩,
    dif_neg (show i + 1 ≠ 0 by omega), Int.add_sub_cancel]

theorem bucketDomain : @collections::bucket#d.spec_wf.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``bucketDomain

theorem bucketStart : @collections::bucket#s5.invariant_entry.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``bucketStart

theorem bucketInitial : @collections::bucket#s5.invariant_entry.2@ := by
  intro key _ _ _ _ _ _ bytes init _ zero _ _ _ _ _ _ index _ _
  rw [init, index, zero]
  exact ⟨by decide, (firstHash _ bytes.2.2).symm⟩

run_cmd do
  checkNativeProofAxioms ``bucketInitial

theorem bucketPrefix1 : @collections::bucket#s5.spec_wf.1@ := by
  iterate 10 intro
  intro zero _ _ size copy limit
  iterate 3 intro
  intro range _ _
  rw [zero, limit, copy, size] at range
  exact range

run_cmd do
  checkNativeProofAxioms ``bucketPrefix1

theorem bucketPrefix2 : @collections::bucket#s5.spec_wf.2@ := by
  iterate 12 intro
  intro zero _ _ size copy limit
  iterate 5 intro
  intro range _ _
  rw [zero, limit, copy, size] at range
  exact range

run_cmd do
  checkNativeProofAxioms ``bucketPrefix2

theorem bucketPrefix3 : @collections::bucket#s5.spec_wf.3@ := by
  iterate 23 intro
  intro zero _ _ size copy limit
  iterate 28 intro
  intro range _ _
  rw [zero, limit, copy, size] at range
  exact range

run_cmd do
  checkNativeProofAxioms ``bucketPrefix3

theorem bucketIncrement : @collections::bucket#s8.overflow.1@ := by
  iterate 27 intro
  intro test yes
  intros
  have lt := entered test yes
  omega

run_cmd do
  checkNativeProofAxioms ``bucketIncrement

theorem bucketAccess : @collections::bucket#s11.precondition.1@ := by
  iterate 30 intro
  intro test yes
  intros
  have lt := entered test yes
  omega

run_cmd do
  checkNativeProofAxioms ``bucketAccess

theorem bucketRange : @collections::bucket#s5.invariant_preserved.1@ := by
  iterate 36 intro
  intro test yes
  intros
  have lt := entered test yes
  omega

run_cmd do
  checkNativeProofAxioms ``bucketRange

theorem bucketDecrease : @collections::bucket#s5.termination.1@ := by
  iterate 36 intro
  intro test yes
  intros
  have lt := entered test yes
  omega

run_cmd do
  checkNativeProofAxioms ``bucketDecrease

theorem bucketProduct : @collections::bucket#s10.overflow.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``bucketProduct

theorem bucketCast : @collections::bucket#s12.overflow.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``bucketCast

theorem bucketSum : @collections::bucket#s13.overflow.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``bucketSum

theorem bucketDivisor : @collections::bucket#s14.div_zero.1@ := by
  intros
  decide

run_cmd do
  checkNativeProofAxioms ``bucketDivisor

theorem bucketStep : @collections::bucket#s5.invariant_preserved.2@ := by
  intro key _ _ _ _ _ _ _ i
  iterate 11 intro
  intro bytes _ _ _ _ _ size copy limit _ _ _ _ index _ hashAt test yes old _
  intro increment _ advanced _ mul _ _ value read cast _ add _ rem _ hash _ _
  have lt := entered test yes
  rw [limit, copy, size] at lt
  rw [hash, rem, add, mul, cast, read, value, old, advanced, increment, hashAt.2]
  exact ⟨Int.emod_lt_of_pos _ (by decide),
    (nextHash (sf_bytes key) i bytes.2.2 index.1 lt).symm⟩

run_cmd do
  checkNativeProofAxioms ``bucketStep

theorem bucketResult : @collections::bucket#s16.postcondition.1@ := by
  iterate 16 intro
  intro size copy limit _ _ _ _ _ range hashAt test no
  rw [exhausted test no range.2, limit, copy, size] at hashAt
  exact hashAt

run_cmd do
  checkNativeProofAxioms ``bucketResult

-- String equality compares lengths first. Only equal-length strings
-- reach the loop, so the same prefix index is valid in both arguments.
private theorem agreed {a b : Int} {guard : Bool} (test : guard = decide (a ≠ b))
    (no : guard = false) : a = b :=
  Classical.byContradiction (of_decide_eq_false (test.symm.trans no))

theorem equalLengthMismatch : @collections::equal#s4.postcondition.1@ := by
  iterate 10 intro
  intro left readLeft _ right readRight test yes
  have different := of_decide_eq_true (test.symm.trans yes)
  rw [readLeft, left, readRight, right] at different
  exact ⟨fun bad => (Bool.false_ne_true bad).elim,
    fun same => (different (congrArg len same)).elim⟩

run_cmd do
  checkNativeProofAxioms ``equalLengthMismatch

theorem equalStart : @collections::equal#s9.invariant_entry.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``equalStart

theorem equalEmptyPrefix : @collections::equal#s9.invariant_entry.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``equalEmptyPrefix

theorem equalLeftIndex1 : @collections::equal#s9.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``equalLeftIndex1

theorem equalRightIndex2 : @collections::equal#s9.spec_wf.2@ := by
  iterate 21 intro
  intro test no
  intros
  have same := agreed test no
  omega

run_cmd do
  checkNativeProofAxioms ``equalRightIndex2

theorem equalLeftIndex3 : @collections::equal#s9.spec_wf.3@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``equalLeftIndex3

theorem equalRightIndex4 : @collections::equal#s9.spec_wf.4@ := by
  iterate 22 intro
  intro test no
  intros
  have same := agreed test no
  omega

run_cmd do
  checkNativeProofAxioms ``equalRightIndex4

theorem equalLeftIndex5 : @collections::equal#s9.spec_wf.5@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``equalLeftIndex5

theorem equalRightIndex6 : @collections::equal#s9.spec_wf.6@ := by
  iterate 31 intro
  intro test no
  intros
  have same := agreed test no
  omega

run_cmd do
  checkNativeProofAxioms ``equalRightIndex6

theorem equalIncrement : @collections::equal#s12.overflow.1@ := by
  iterate 37 intro
  intro test yes
  intros
  have lt := entered test yes
  omega

run_cmd do
  checkNativeProofAxioms ``equalIncrement

theorem equalLeftRead : @collections::equal#s14.precondition.1@ := by
  iterate 39 intro
  intro test yes
  intros
  have lt := entered test yes
  omega

run_cmd do
  checkNativeProofAxioms ``equalLeftRead

theorem equalRange : @collections::equal#s9.invariant_preserved.1@ := by
  iterate 44 intro
  intro test yes
  intros
  have lt := entered test yes
  omega

run_cmd do
  checkNativeProofAxioms ``equalRange

theorem equalDecrease : @collections::equal#s9.termination.1@ := by
  iterate 44 intro
  intro test yes
  intros
  have lt := entered test yes
  omega

run_cmd do
  checkNativeProofAxioms ``equalDecrease

theorem equalRightRead : @collections::equal#s15.precondition.1@ := by
  iterate 27 intro
  intro compare no
  iterate 12 intro
  intro test yes
  intros
  have same := agreed compare no
  have lt := entered test yes
  omega

run_cmd do
  checkNativeProofAxioms ``equalRightRead

theorem equalByteMismatch : @collections::equal#s18.postcondition.1@ := by
  intro a b
  iterate 51 intro
  intro left readLeft _ right readRight test yes
  have different := of_decide_eq_true (test.symm.trans yes)
  rw [readLeft, left, readRight, right] at different
  refine ⟨fun bad => (Bool.false_ne_true bad).elim, ?_⟩
  intro same
  change sf_bytes a = sf_bytes b at same
  rw [same] at different
  exact (different rfl).elim

run_cmd do
  checkNativeProofAxioms ``equalByteMismatch

theorem equalStep : @collections::equal#s9.invariant_preserved.2@ := by
  iterate 12 intro
  intro i
  iterate 30 intro
  intro before _ _ old _ increment _ advanced _ _ left readLeft _ right readRight test no _
  intro k bound
  have same := agreed test no
  rw [readLeft, left, readRight, right, old] at same
  by_cases last : k = i
  · rw [last]
    exact same
  · exact before k (by omega)

run_cmd do
  checkNativeProofAxioms ``equalStep

theorem equalResult : @collections::equal#s19.postcondition.1@ := by
  intro a b
  iterate 20 intro
  intro compare no
  iterate 10 intro
  intro range before test done
  have same := agreed compare no
  have last := exhausted test done range.2
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  change sf_bytes a = sf_bytes b
  apply Makoto.Seq.ext (by omega)
  intro i lo hi
  exact before i (by omega)

run_cmd do
  checkNativeProofAxioms ``equalResult

-- Searching a bucket. On a hit the copied index is the returned
-- position. On a miss the entry fold excludes the key for one more item.
theorem findResultIndex : @collections::find#d.spec_wf.1@ := by
  iterate 9 intro
  intro index inside
  exact ⟨index.1, inside⟩

run_cmd do
  checkNativeProofAxioms ``findResultIndex

theorem findWholeChain : @collections::find#d.spec_wf.2@ := by
  intro _ _ _ _ _ _ _
  exact ⟨len_nonneg _, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``findWholeChain

theorem findStart : @collections::find#s6.invariant_entry.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``findStart

theorem findEmptyPrefix : @collections::find#s6.invariant_entry.2@ := by
  iterate 8 intro
  intro empty absent zero _ _ _ _ _ index _ _
  rw [index, zero, empty]
  exact absent

run_cmd do
  checkNativeProofAxioms ``findEmptyPrefix

theorem findPrefix1 : @collections::find#s6.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``findPrefix1

theorem findPrefix2 : @collections::find#s6.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``findPrefix2

theorem findPrefix3 : @collections::find#s6.spec_wf.3@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``findPrefix3

theorem findIncrement : @collections::find#s9.overflow.1@ := by
  iterate 24 intro
  intro test yes
  intros
  have lt := entered test yes
  omega

run_cmd do
  checkNativeProofAxioms ``findIncrement

theorem findRead : @collections::find#s11.bounds.1@ := by
  iterate 26 intro
  intro test yes
  intros
  have lt := entered test yes
  omega

run_cmd do
  checkNativeProofAxioms ``findRead

theorem findRange : @collections::find#s6.invariant_preserved.1@ := by
  iterate 29 intro
  intro test yes
  intros
  have lt := entered test yes
  omega

run_cmd do
  checkNativeProofAxioms ``findRange

theorem findDecrease : @collections::find#s6.termination.1@ := by
  iterate 29 intro
  intro test yes
  intros
  have lt := entered test yes
  omega

run_cmd do
  checkNativeProofAxioms ``findDecrease

theorem findHit : @collections::find#s15.postcondition.1@ := by
  iterate 38 intro
  intro index _ inside equal copy hit result _
  rw [index] at inside equal
  subst result
  exact ⟨inside, equal.mp (copy.symm.trans hit)⟩

run_cmd do
  checkNativeProofAxioms ``findHit

theorem findStepIndex : @collections::find#s16.precondition.1@ := by
  iterate 37 intro
  intro index bounds inside _ _ _
  rw [← index]
  exact ⟨bounds.1, inside⟩

run_cmd do
  checkNativeProofAxioms ``findStepIndex

theorem findStepPrefix : @collections::find#s17.spec_wf.1@ := by
  iterate 37 intro
  intro index bounds inside _ _ _ _
  rw [← index]
  exact ⟨bounds.1, Int.le_of_lt inside⟩

run_cmd do
  checkNativeProofAxioms ``findStepPrefix

theorem findStepKey : @collections::find#s17.spec_wf.2@ := by
  iterate 37 intro
  intro index bounds inside _ _ _ _
  rw [← index]
  exact ⟨bounds.1, inside⟩

run_cmd do
  checkNativeProofAxioms ``findStepKey

theorem findStepValue : @collections::find#s17.spec_wf.3@ := by
  exact findStepKey

run_cmd do
  checkNativeProofAxioms ``findStepValue

theorem findOtherKey : @collections::find#s17.precondition.1@ := by
  iterate 28 intro
  intro absent _ _ old
  iterate 5 intro
  intro index _ _ equal copy miss _
  rw [index] at equal
  rw [← old] at absent
  refine ⟨fun same => ?_, absent⟩
  exact Bool.false_ne_true (miss.symm.trans (copy.trans (equal.mpr same)))

run_cmd do
  checkNativeProofAxioms ``findOtherKey

theorem findStep : @collections::find#s6.invariant_preserved.2@ := by
  iterate 31 intro
  intro old _ increment _ advanced
  iterate 7 intro
  intro append absent _
  rw [advanced, increment, ← old, append]
  exact absent

run_cmd do
  checkNativeProofAxioms ``findStep

theorem findMiss : @collections::find#s19.postcondition.1@ := by
  iterate 15 intro
  intro size _ limit _ _ _ _ range absent test done result _
  rw [exhausted test done range.2, limit, size] at absent
  subst result
  exact absent

run_cmd do
  checkNativeProofAxioms ``findMiss

end NativeProof.CollectionSearch
