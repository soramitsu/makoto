-- The table view visits four chains in order. Each step indexes the
-- chain twice and passes its full length to the entry fold.
namespace NativeProof.StoreMapView
open Makoto.Seq NativeProof.StoreOrigin

theorem firstChain : @collections::collections::HashMap<string::String,Vec<u8>>::view#d.spec_wf.1@ := by
  intro _ shape
  rw [shape.1]
  decide

run_cmd do
  checkNativeProofAxioms ``firstChain

theorem firstLength : @collections::collections::HashMap<string::String,Vec<u8>>::view#d.spec_wf.2@ := by
  exact firstChain

run_cmd do
  checkNativeProofAxioms ``firstLength

theorem firstCount : @collections::collections::HashMap<string::String,Vec<u8>>::view#d.spec_wf.3@ := by
  intro _ _
  exact ⟨len_nonneg _, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``firstCount

theorem secondChain : @collections::collections::HashMap<string::String,Vec<u8>>::view#d.spec_wf.4@ := by
  intro _ shape _
  rw [shape.1]
  decide

run_cmd do
  checkNativeProofAxioms ``secondChain

theorem secondLength : @collections::collections::HashMap<string::String,Vec<u8>>::view#d.spec_wf.5@ := by
  exact secondChain

run_cmd do
  checkNativeProofAxioms ``secondLength

theorem secondCount : @collections::collections::HashMap<string::String,Vec<u8>>::view#d.spec_wf.6@ := by
  intro _ _ _
  exact ⟨len_nonneg _, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``secondCount

theorem thirdChain : @collections::collections::HashMap<string::String,Vec<u8>>::view#d.spec_wf.7@ := by
  intro _ shape _ _
  rw [shape.1]
  decide

run_cmd do
  checkNativeProofAxioms ``thirdChain

theorem thirdLength : @collections::collections::HashMap<string::String,Vec<u8>>::view#d.spec_wf.8@ := by
  exact thirdChain

run_cmd do
  checkNativeProofAxioms ``thirdLength

theorem thirdCount : @collections::collections::HashMap<string::String,Vec<u8>>::view#d.spec_wf.9@ := by
  intro _ _ _ _
  exact ⟨len_nonneg _, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``thirdCount

theorem fourthChain : @collections::collections::HashMap<string::String,Vec<u8>>::view#d.spec_wf.10@ := by
  intro _ shape _ _ _
  rw [shape.1]
  decide

run_cmd do
  checkNativeProofAxioms ``fourthChain

theorem fourthLength : @collections::collections::HashMap<string::String,Vec<u8>>::view#d.spec_wf.11@ := by
  exact fourthChain

run_cmd do
  checkNativeProofAxioms ``fourthLength

theorem fourthCount : @collections::collections::HashMap<string::String,Vec<u8>>::view#d.spec_wf.12@ := by
  intro _ _ _ _ _
  exact ⟨len_nonneg _, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``fourthCount

theorem viewBounded : @collections::collections::HashMap<string::String,Vec<u8>>::view#d.refinement.1@ := by
  intro _ _
  exact entriesBounded _ _ _

run_cmd do
  checkNativeProofAxioms ``viewBounded

-- Each chain comes from its own vec_new call. Recover its contents
-- from the allocation result, the move and the array constructor.
theorem firstEmpty : @collections::collections::HashMap<string::String,Vec<u8>>::new#s6.precondition.1@ := by
  intro chain _ _ _ _ _ _ _ _ _
  intro _ empty _ move _ _ _ _ _ _ _ _ _ _ _ _
  intro layout _ table _
  rw [table, layout, move]
  change len chain.elems = 0
  rw [empty]
  rfl

run_cmd do
  checkNativeProofAxioms ``firstEmpty

theorem secondEmpty : @collections::collections::HashMap<string::String,Vec<u8>>::new#s6.precondition.2@ := by
  intro _ _ chain _ _ _ _ _ _ _
  intro _ _ _ _ _ empty _ move _ _ _ _ _ _ _ _
  intro layout _ table _
  rw [table, layout, move]
  change len chain.elems = 0
  rw [empty]
  rfl

run_cmd do
  checkNativeProofAxioms ``secondEmpty

theorem thirdEmpty : @collections::collections::HashMap<string::String,Vec<u8>>::new#s6.precondition.3@ := by
  intro _ _ _ _ chain _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ empty _ move _ _ _ _
  intro layout _ table _
  rw [table, layout, move]
  change len chain.elems = 0
  rw [empty]
  rfl

run_cmd do
  checkNativeProofAxioms ``thirdEmpty

theorem fourthEmpty : @collections::collections::HashMap<string::String,Vec<u8>>::new#s6.precondition.4@ := by
  intro _ _ _ _ _ _ chain _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ empty _ move
  intro layout _ table _
  rw [table, layout, move]
  change len chain.elems = 0
  rw [empty]
  rfl

run_cmd do
  checkNativeProofAxioms ``fourthEmpty

theorem newResult : @collections::collections::HashMap<string::String,Vec<u8>>::new#s7.postcondition.1@ := by
  iterate 30 intro
  intro valid empty
  exact ⟨valid, empty⟩

run_cmd do
  checkNativeProofAxioms ``newResult

end NativeProof.StoreMapView
