-- Track the selected bucket from the initial search through the mutable
-- loan. The map update and the return value are verified in StoreReturns.
namespace NativeProof.StoreMapDelete
open MakotoPkg MakotoPkg.m_collections Makoto.V2
open NativeProof.StoreOrigin

theorem searchBound : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s2.bounds.1@ := by
  iterate 5 intro
  intro table _ _ _ hash read bucket _
  rw [table.1, bucket, read]
  exact hash.1

theorem hitValid : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s5.precondition.1@ := by
  intros
  assumption

theorem hitBucket : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s5.precondition.2@ := by
  iterate 12 intro
  intro bound hash read bucket
  iterate 10 intro
  rw [bucket, read]
  exact ⟨⟨bound.1, hash.1⟩, hash.2.symm⟩

theorem hitEntry : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s5.precondition.3@ := by
  intro _ _ _ _ _ _ search opt i
  iterate 8 intro
  intro bucket _ _ _ found bind _ selected bound
  subst search
  subst opt
  dsimp only at found
  rw [← bucket]
  exact ⟨⟨bound.1, found.1⟩, found.2⟩

theorem eraseBound : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s6.bounds.1@ := by
  iterate 17 intro
  intro bucket _ bound
  iterate 7 intro
  rw [← bucket]
  exact bound

theorem eraseShape : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s7.precondition.1@ := by
  iterate 10 intro
  intro table _ _ _ hash read bucket bound
  iterate 13 intro
  exact ⟨⟨table.1, bound.1⟩, by rw [bucket, read]; exact hash.1⟩

theorem eraseSelection : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s7.precondition.2@ := by
  intro _ _ _ _ _ _ search opt i _
  iterate 8 intro
  intro bucket _ _ _ found bind _ selected _ _ loan _ _
  subst search
  subst opt
  dsimp only at found
  rw [loan, ← bucket]
  exact ⟨rfl, found.1⟩

theorem originalValid : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s9.precondition.1@ := by
  intros
  assumption

theorem originalBucket : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s9.precondition.2@ := by
  iterate 18 intro
  intro bound hash read bucket
  iterate 23 intro
  rw [bucket, read]
  exact ⟨⟨bound.1, hash.1⟩, hash.2.symm⟩

theorem originalEntry : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s9.precondition.3@ := by
  intro _ _ _ _ _ _ search opt i
  iterate 14 intro
  intro bucket _ _ _ found bind _ selected bound
  iterate 13 intro
  subst search
  subst opt
  dsimp only at found
  rw [← bucket]
  exact ⟨⟨bound.1, found.1⟩, found.2⟩

-- The mutable receiver is rebuilt by replacing the selected vector.
-- Re-derive the read at that index from the loan bounds, independently
-- of the saved update equality from the helper call.
theorem remainingEntries : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s9.precondition.4@ := by
  iterate 33 intro
  intro loan index bound _ _ _ erased _ write _ _ _
  rw [write, ← loan]
  dsimp only [list_set]
  rw [Makoto.Seq.get_update_hit _ _ index.1 bound]
  exact erased

theorem updatedBucket : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s9.precondition.5@ := by
  iterate 33 intro
  intro loan index bound
  iterate 5 intro
  intro write _ _ _
  rw [write, ← loan]
  dsimp only [list_set]
  rw [Makoto.Seq.get_update_hit _ _ index.1 bound]

theorem missValid : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s17.precondition.1@ := by
  intros
  assumption

theorem missBucket : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s17.precondition.2@ := by
  iterate 11 intro
  intro bound hash read bucket
  iterate 8 intro
  rw [bucket, read]
  exact ⟨⟨bound.1, hash.1⟩, hash.2.symm⟩

theorem missChain : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s17.precondition.3@ := by
  intro _ _ _ _ _ _ search opt
  iterate 8 intro
  intro bucket _ _ _ found bind miss
  subst search
  rw [← bucket]
  cases opt with
  | none => exact found
  | some _ => contradiction

-- Establish absence in the whole map directly from the search and
-- valid placement, without using the table_miss call's conclusion.
theorem missTable : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s18.precondition.1@ := by
  intro table key _ _ _ i search opt
  intro _ _ valid _ hash read bucket _ index bound _ _ found bind miss _
  have same := (index.trans bucket).trans read
  have range : 0 ≤ i ∧ i < 4 := ⟨bound.1, by rw [same]; exact hash.1⟩
  have view := selectedBucket table _ i range (same.trans hash.2) valid
  unfold Set.contains Map.dom Map.contains
  rw [view]
  subst search
  cases opt with
  | none => exact found
  | some _ => contradiction

run_cmd do
  checkNativeProofAxioms ``searchBound
  checkNativeProofAxioms ``hitValid
  checkNativeProofAxioms ``hitBucket
  checkNativeProofAxioms ``hitEntry
  checkNativeProofAxioms ``eraseBound
  checkNativeProofAxioms ``eraseShape
  checkNativeProofAxioms ``eraseSelection
  checkNativeProofAxioms ``originalValid
  checkNativeProofAxioms ``originalBucket
  checkNativeProofAxioms ``originalEntry
  checkNativeProofAxioms ``remainingEntries
  checkNativeProofAxioms ``updatedBucket
  checkNativeProofAxioms ``missValid
  checkNativeProofAxioms ``missBucket
  checkNativeProofAxioms ``missChain
  checkNativeProofAxioms ``missTable

end NativeProof.StoreMapDelete
