-- Ground put and delete start from opposite stores. In both examples
-- the saved value must restore the entire old map, including other keys.
namespace NativeProof.StoreOrigin.WriteExamples
open MakotoPkg MakotoPkg.m_kvstore MakotoPkg.m_collections Makoto.V2
open NativeProof.StoreOrigin.CollectionExamples
open NativeProof.StoreOrigin.PublicExamples
open NativeProof.StoreOrigin.UndoExamples
noncomputable section

private def removed : StoreFields := ⟨sf_empty_table, some (undoHead (some (lit 1)))⟩

private theorem sliceOK (n : Int) (ok : vecOK (lit n)) :
    0 ≤ Makoto.Seq.len [n] ∧ Makoto.Seq.len [n] ≤ 18446744073709551615 ∧ bytes [n] :=
  ⟨show (0 : Int) ≤ 1 by decide, ok.2.1, ok.2.2⟩

private theorem savedOK : ∀ v, some (lit 1) = some v → vecOK v := by
  intro v eq
  cases eq
  exact firstOK

private theorem putView :
    sf_view firstWrite = Map.insert (sf_view (bareStore sf_empty_table)) [107] [1] := by
  change contents (PublicExamples.singleton 1) = Map.insert (contents sf_empty_table) [107] [1]
  rw [emptyView, singletonView _ firstOK]

-- Removing the sole key gives the same view as undoing the first write.
private theorem deleteView :
    sf_view removed = Map.remove (sf_view (bareStore (PublicExamples.singleton 1))) [107] :=
  firstRestore

private theorem present :
    Set.contains (Map.dom (contents (PublicExamples.singleton 1))) [107] = true := by
  rw [singletonView _ firstOK]
  simp [Set.contains, Map.dom, Map.contains, Map.insert]

private theorem prior :
    Map.get (contents (PublicExamples.singleton 1)) [107] = some [1] := by
  rw [singletonView _ firstOK]
  simp [Map.get, Map.insert]

private theorem deleteOrigin :
    sf_origin removed = sf_origin (bareStore (PublicExamples.singleton 1)) := by
  apply putOrDelete _ _ (undoHead (some (lit 1))) rfl rfl _ (.inr deleteView)
      (headAdmitted _ (viewBounded removed) (some (lit 1)) savedOK)
  exact prior.symm

-- Setting k to [1] saves its previous absence.
theorem putShape : @kvstore::@example5#d.example.1@ := by
  exact ⟨bareEmptyOK, sliceOK 107 keyOK, sliceOK 1 firstOK, afterPutOK.1⟩

run_cmd do
  checkNativeProofAxioms ``putShape

theorem putValid : @kvstore::@example5#d.example.2@ := by
  exact emptyValid

run_cmd do
  checkNativeProofAxioms ``putValid

theorem putKey : @kvstore::@example5#d.example.3@ := by
  exact keyAscii

run_cmd do
  checkNativeProofAxioms ``putKey

theorem putResult : @kvstore::@example5#d.example.4@ := by
  refine ⟨singletonValid 1 firstOK, fun _ => putView, ?_, ?_, firstOrigin.symm, ?_, ?_⟩
  · intro err
    exact ((by decide : (0 : Int) ≠ 1) err).elim
  · intro _ missing
    contradiction
  · intro _
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    change ¬ Set.contains (Map.dom (contents sf_empty_table)) [107] = true
    rw [emptyView]
    decide
  · intro err
    exact ((by decide : (0 : Int) ≠ 1) err).elim

run_cmd do
  checkNativeProofAxioms ``putResult

theorem putInput : @kvstore::@example5#d.refinement.1@ := by
  intro _
  exact emptyValid

run_cmd do
  checkNativeProofAxioms ``putInput

theorem putDepth : @kvstore::@example5#d.refinement.2@ := by
  intro _ _ _
  trivial

run_cmd do
  checkNativeProofAxioms ``putDepth

theorem putOutput : @kvstore::@example5#d.refinement.3@ := by
  intro _ _ _ _ _
  exact singletonValid 1 firstOK

run_cmd do
  checkNativeProofAxioms ``putOutput

theorem putTableKey : @kvstore::@example5#d.spec_wf.1@ := by
  exact keyAscii

run_cmd do
  checkNativeProofAxioms ``putTableKey

theorem putHistoryKey : @kvstore::@example5#d.spec_wf.2@ := by
  intro _ _
  exact keyAscii

run_cmd do
  checkNativeProofAxioms ``putHistoryKey

-- A successful insertion cannot leave the undo stack empty.
theorem missingShape : @kvstore::@example6#d.example.1@ := by
  exact ⟨bareEmptyOK, sliceOK 107 keyOK, sliceOK 1 firstOK, bareEmptyOK⟩

run_cmd do
  checkNativeProofAxioms ``missingShape

theorem missingValid : @kvstore::@example6#d.example.2@ := by
  exact putValid

run_cmd do
  checkNativeProofAxioms ``missingValid

theorem missingKey : @kvstore::@example6#d.example.3@ := by
  exact putKey

run_cmd do
  checkNativeProofAxioms ``missingKey

theorem missingResult : @kvstore::@example6#d.example.4@ := by
  intro accepted
  exact (accepted.2.2.2.1 rfl) rfl

run_cmd do
  checkNativeProofAxioms ``missingResult

theorem missingInput : @kvstore::@example6#d.refinement.1@ := by
  exact putInput

run_cmd do
  checkNativeProofAxioms ``missingInput

theorem missingOutput : @kvstore::@example6#d.refinement.2@ := by
  exact putInput

run_cmd do
  checkNativeProofAxioms ``missingOutput

-- Deleting k saves [1] and reports that the key was present.
theorem deleteShape : @kvstore::@example7#d.example.1@ := by
  exact ⟨bareSingleOK, sliceOK 107 keyOK,
    ⟨⟨emptyOK, (headAdmitted Map.empty emptyBounded (some (lit 1)) savedOK).2⟩, emptyValid⟩⟩

run_cmd do
  checkNativeProofAxioms ``deleteShape

theorem deleteValid : @kvstore::@example7#d.example.2@ := by
  exact singletonValid 1 firstOK

run_cmd do
  checkNativeProofAxioms ``deleteValid

theorem deleteKey : @kvstore::@example7#d.example.3@ := by
  exact keyAscii

run_cmd do
  checkNativeProofAxioms ``deleteKey

theorem deleteResult : @kvstore::@example7#d.example.4@ := by
  refine ⟨emptyValid, ⟨?_, fun bad => (bad rfl).elim⟩, deleteOrigin, ?_, ?_⟩
  · exact fun _ => ⟨deleteView, ⟨fun _ => present, fun _ => rfl⟩⟩
  · exact fun _ => ⟨⟨rfl, rfl⟩, prior⟩
  · intro err
    exact ((by decide : (0 : Int) ≠ 1) err).elim

run_cmd do
  checkNativeProofAxioms ``deleteResult

theorem deleteInput : @kvstore::@example7#d.refinement.1@ := by
  intro _ _
  exact singletonValid 1 firstOK

run_cmd do
  checkNativeProofAxioms ``deleteInput

theorem deleteDepth : @kvstore::@example7#d.refinement.2@ := by
  intro _ _
  trivial

run_cmd do
  checkNativeProofAxioms ``deleteDepth

theorem deleteOutput : @kvstore::@example7#d.refinement.3@ := by
  intro _ _ _ _
  exact emptyValid

run_cmd do
  checkNativeProofAxioms ``deleteOutput

theorem deleteTableKey : @kvstore::@example7#d.spec_wf.1@ := by
  exact keyAscii

run_cmd do
  checkNativeProofAxioms ``deleteTableKey

theorem deleteHistoryKey : @kvstore::@example7#d.spec_wf.2@ := by
  intro _
  exact keyAscii

run_cmd do
  checkNativeProofAxioms ``deleteHistoryKey

-- The same deletion with a false result contradicts membership of k.
theorem wrongFlagShape : @kvstore::@example8#d.example.1@ := by
  exact deleteShape

run_cmd do
  checkNativeProofAxioms ``wrongFlagShape

theorem wrongFlagValid : @kvstore::@example8#d.example.2@ := by
  exact deleteValid

run_cmd do
  checkNativeProofAxioms ``wrongFlagValid

theorem wrongFlagKey : @kvstore::@example8#d.example.3@ := by
  exact deleteKey

run_cmd do
  checkNativeProofAxioms ``wrongFlagKey

theorem wrongFlagResult : @kvstore::@example8#d.example.4@ := by
  intro accepted
  have wrong := ((accepted.2.1.1 rfl).2).mpr present
  exact Bool.false_ne_true wrong

run_cmd do
  checkNativeProofAxioms ``wrongFlagResult

theorem wrongFlagInput : @kvstore::@example8#d.refinement.1@ := by
  exact deleteInput

run_cmd do
  checkNativeProofAxioms ``wrongFlagInput

theorem wrongFlagDepth : @kvstore::@example8#d.refinement.2@ := by
  exact deleteDepth

run_cmd do
  checkNativeProofAxioms ``wrongFlagDepth

theorem wrongFlagOutput : @kvstore::@example8#d.refinement.3@ := by
  exact deleteOutput

run_cmd do
  checkNativeProofAxioms ``wrongFlagOutput

theorem wrongFlagTableKey : @kvstore::@example8#d.spec_wf.1@ := by
  exact deleteTableKey

run_cmd do
  checkNativeProofAxioms ``wrongFlagTableKey

theorem wrongFlagHistoryKey : @kvstore::@example8#d.spec_wf.2@ := by
  exact deleteHistoryKey

run_cmd do
  checkNativeProofAxioms ``wrongFlagHistoryKey

end
end NativeProof.StoreOrigin.WriteExamples
