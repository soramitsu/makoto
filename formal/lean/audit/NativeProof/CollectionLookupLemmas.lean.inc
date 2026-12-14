-- Original calls supply the base, step and recursive equations under
-- branch guards. Split on those guards before using the equations.
namespace NativeProof.CollectionLookupLemmas
open Makoto.Seq

theorem otherValidDomain : @collections::lookup_other#d.spec_wf.1@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``otherValidDomain

theorem otherQueryDomain : @collections::lookup_other#d.spec_wf.2@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``otherQueryDomain

theorem otherFoldGet : @collections::lookup_other#d.spec_wf.3@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``otherFoldGet

theorem otherFoldContains : @collections::lookup_other#d.spec_wf.4@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``otherFoldContains

theorem otherLast : @collections::lookup_other#s2.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``otherLast

theorem otherValidLast : @collections::lookup_other#s2.precondition.2@ := by
  intros
  rw [Int.sub_add_cancel]
  assumption

run_cmd do
  checkNativeProofAxioms ``otherValidLast

theorem otherHashKey : @collections::lookup_other#s3.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``otherHashKey

theorem otherDistinctHash : @collections::lookup_other#s3.precondition.1@ := by
  intro entries n b q base _ _ _ _ _ other _ _ last _
  rw [last]
  exact Ne.symm other

run_cmd do
  checkNativeProofAxioms ``otherDistinctHash

theorem otherShorter : @collections::lookup_other#s4.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``otherShorter

theorem otherPrefixValid : @collections::lookup_other#s4.precondition.2@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``otherPrefixValid

theorem otherDifferentBucket : @collections::lookup_other#s4.precondition.3@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``otherDifferentBucket

theorem otherDecrease : @collections::lookup_other#s4.termination.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``otherDecrease

theorem otherStep : @collections::lookup_other#s5.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``otherStep

theorem otherBefore : @collections::lookup_other#s6.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``otherBefore

theorem otherKey : @collections::lookup_other#s6.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``otherKey

theorem otherValue : @collections::lookup_other#s6.spec_wf.3@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``otherValue

theorem otherDifferentKey : @collections::lookup_other#s6.precondition.1@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``otherDifferentKey

theorem otherGet : @collections::lookup_other#d.lemma.1@ := by
  intro entries n b q base _ _ _ _ _ _ casesN zero _ _ _ _ smaller _ step preserve _
  rcases casesN with empty | more
  · rw [empty, zero empty]
  · rw [Int.sub_add_cancel] at step
    rw [step more]
    exact (preserve more).trans (smaller more)

run_cmd do
  checkNativeProofAxioms ``otherGet

theorem otherContains : @collections::lookup_other#d.lemma.2@ := by
  intro entries n b q base _ _ _ _ _ _ casesN zero _ _ _ _ _ smaller step _ preserve
  rcases casesN with empty | more
  · rw [empty, zero empty]
  · rw [Int.sub_add_cancel] at step
    rw [step more]
    exact (preserve more).trans (smaller more)

run_cmd do
  checkNativeProofAxioms ``otherContains

-- A key absent after insertion differs from the inserted key. Thus
-- membership at the query was unchanged by this insertion.
theorem absentImpossible : @collections::absent_step#s2.assert.1@ := by
  intro m k v q _ _ _ _ missing same _ present
  subst q
  exact missing present

run_cmd do
  checkNativeProofAxioms ``absentImpossible

theorem absentOtherKey : @collections::absent_step#s3.precondition.1@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``absentOtherKey

theorem absentDistinct : @collections::absent_step#d.lemma.1@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``absentDistinct

theorem absentBefore : @collections::absent_step#d.lemma.2@ := by
  intro m k v q _ _ _ _ missing _ _ _ different _ preserve present
  exact missing ((preserve different).mpr present)

run_cmd do
  checkNativeProofAxioms ``absentBefore

-- First peel off the last insertion in the fold over the empty map.
-- The recursive call transfers absence to the fold over the given base.
theorem missingInitialDomain : @collections::lookup_missing#d.spec_wf.1@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``missingInitialDomain

theorem missingBaseDomain : @collections::lookup_missing#d.spec_wf.2@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``missingBaseDomain

theorem missingEmptyStep : @collections::lookup_missing#s2.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``missingEmptyStep

theorem missingEmptyPrefix : @collections::lookup_missing#s3.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``missingEmptyPrefix

theorem missingEmptyKey : @collections::lookup_missing#s3.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``missingEmptyKey

theorem missingEmptyValue : @collections::lookup_missing#s3.spec_wf.3@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``missingEmptyValue

theorem missingAfterInsert : @collections::lookup_missing#s3.precondition.1@ := by
  intro entries n q base _ _ _ _ missing _ _ step
  rw [Int.sub_add_cancel] at step
  rw [← step]
  exact missing

run_cmd do
  checkNativeProofAxioms ``missingAfterInsert

theorem missingShorter : @collections::lookup_missing#s4.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``missingShorter

theorem missingPrefixAbsent : @collections::lookup_missing#s4.precondition.2@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``missingPrefixAbsent

theorem missingBaseAbsent : @collections::lookup_missing#s4.precondition.3@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``missingBaseAbsent

theorem missingDecrease : @collections::lookup_missing#s4.termination.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``missingDecrease

theorem missingBaseStep : @collections::lookup_missing#s5.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``missingBaseStep

theorem missingBefore : @collections::lookup_missing#s6.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``missingBefore

theorem missingKey : @collections::lookup_missing#s6.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``missingKey

theorem missingValue : @collections::lookup_missing#s6.spec_wf.3@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``missingValue

theorem missingPreserve : @collections::lookup_missing#s6.precondition.1@ := by
  intros
  constructor <;> assumption

run_cmd do
  checkNativeProofAxioms ``missingPreserve

theorem missingResult : @collections::lookup_missing#d.lemma.1@ := by
  intro entries n q base _ _ _ _ _ absent casesN zero _ _ _ _ step preserve
  rcases casesN with empty | more
  · rw [empty, zero empty]
    exact absent
  · rw [Int.sub_add_cancel] at step
    rw [step more]
    exact preserve more

run_cmd do
  checkNativeProofAxioms ``missingResult

-- An earlier entry stays present whether a later insertion replaces
-- its value or leaves it unchanged.
theorem prefixHasDomain : @collections::prefix_has#d.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasDomain

theorem prefixHasIndex : @collections::prefix_has#d.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasIndex

theorem prefixHasLast : @collections::prefix_has#s0.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasLast

theorem prefixHasHerePrefix : @collections::prefix_has#s2.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasHerePrefix

theorem prefixHasHereKey : @collections::prefix_has#s2.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasHereKey

theorem prefixHasHereValue : @collections::prefix_has#s2.spec_wf.3@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasHereValue

theorem prefixHasShorter : @collections::prefix_has#s3.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasShorter

theorem prefixHasDecrease : @collections::prefix_has#s3.termination.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasDecrease

theorem prefixHasLastKey : @collections::prefix_has#s4.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasLastKey

theorem prefixHasEarlierKey : @collections::prefix_has#s4.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasEarlierKey

theorem prefixHasReplacedPrefix : @collections::prefix_has#s5.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasReplacedPrefix

theorem prefixHasReplacedKey : @collections::prefix_has#s5.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasReplacedKey

theorem prefixHasReplacedValue : @collections::prefix_has#s5.spec_wf.3@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasReplacedValue

theorem prefixHasBefore : @collections::prefix_has#s6.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasBefore

theorem prefixHasKey : @collections::prefix_has#s6.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasKey

theorem prefixHasValue : @collections::prefix_has#s6.spec_wf.3@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasValue

theorem prefixHasQuery : @collections::prefix_has#s6.spec_wf.4@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``prefixHasQuery

theorem prefixHasDifferent : @collections::prefix_has#s6.precondition.1@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``prefixHasDifferent

theorem prefixHasResult : @collections::prefix_has#d.lemma.1@ := by
  intro entries n i _ _ step casesI _ here earlier casesKey _ replaced _ unchanged
  rw [Int.sub_add_cancel] at step
  rw [step]
  rcases casesI with last | before
  · subst i
    exact here rfl
  · rcases casesKey before with same | different
    · rw [← same]
      exact replaced before same
    · exact (unchanged before different).mpr (earlier before)

run_cmd do
  checkNativeProofAxioms ``prefixHasResult

-- A valid chain rules out replacement. The query was already present
-- in the shorter prefix, where the last key was absent.
theorem foundValidDomain : @collections::lookup_found#d.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundValidDomain

theorem foundFoldDomain : @collections::lookup_found#d.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundFoldDomain

theorem foundQuery : @collections::lookup_found#d.spec_wf.3@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundQuery

theorem foundValue : @collections::lookup_found#d.spec_wf.4@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundValue

theorem foundLast : @collections::lookup_found#s0.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundLast

theorem foundHerePrefix : @collections::lookup_found#s2.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundHerePrefix

theorem foundHereKey : @collections::lookup_found#s2.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundHereKey

theorem foundHereValue : @collections::lookup_found#s2.spec_wf.3@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundHereValue

theorem foundLastIndex : @collections::lookup_found#s3.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundLastIndex

theorem foundValidLast : @collections::lookup_found#s3.precondition.2@ := by
  intros
  rw [Int.sub_add_cancel]
  assumption

run_cmd do
  checkNativeProofAxioms ``foundValidLast

theorem foundShorter : @collections::lookup_found#s4.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundShorter

theorem foundLastKey : @collections::lookup_found#s5.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundLastKey

theorem foundEarlierKey : @collections::lookup_found#s5.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundEarlierKey

theorem foundDistinct : @collections::lookup_found#s5.assert.1@ := by
  intro entries n b i base _ _ _ _ _ _ _ _ fresh present same
  rw [same] at fresh
  exact fresh present

run_cmd do
  checkNativeProofAxioms ``foundDistinct

theorem foundRecursiveBounds : @collections::lookup_found#s6.precondition.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundRecursiveBounds

theorem foundPrefixValid : @collections::lookup_found#s6.precondition.2@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``foundPrefixValid

theorem foundDecrease : @collections::lookup_found#s6.termination.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundDecrease

theorem foundBefore : @collections::lookup_found#s7.spec_wf.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundBefore

theorem foundKey : @collections::lookup_found#s7.spec_wf.2@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundKey

theorem foundNewValue : @collections::lookup_found#s7.spec_wf.3@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundNewValue

theorem foundEarlier : @collections::lookup_found#s7.spec_wf.4@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``foundEarlier

theorem foundDifferent : @collections::lookup_found#s7.precondition.1@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``foundDifferent

theorem foundResult : @collections::lookup_found#d.lemma.1@ := by
  intro entries n b i base _ _ _ _ step casesI here _ _ _ _ _ _ earlier unchanged _
  rw [Int.sub_add_cancel] at step
  rw [step]
  rcases casesI with last | before
  · subst i
    exact here rfl
  · exact (unchanged before).trans (earlier before)

run_cmd do
  checkNativeProofAxioms ``foundResult

end NativeProof.CollectionLookupLemmas
