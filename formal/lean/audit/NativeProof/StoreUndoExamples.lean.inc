-- A single write of "k" to an empty store can be undone. With no
-- history, the same success flag would contradict the return contract.
namespace NativeProof.StoreOrigin.UndoExamples
open MakotoPkg MakotoPkg.m_kvstore MakotoPkg.m_collections Makoto.V2
open NativeProof.StoreOrigin.CollectionExamples NativeProof.StoreOrigin.PublicExamples
noncomputable section

def undoHead (prev : Option (Vec Int)) : Node :=
  ⟨m_string.sf_from_bytes (lit 107), prev, none, 0⟩

-- The same depth-zero node covers the first insertion and deletion
-- of an existing value. Only the optional saved byte vector differs.
theorem headAdmitted (m : Table) (hm : bounded m) (prev : Option (Vec Int))
    (h : ∀ v, prev = some v → vecOK v) : admitted m (some (undoHead prev)) := by
  refine ⟨hm, ?_⟩
  intro n eq
  cases eq
  refine ⟨⟨keyOK, h, ?_, ?_, ?_⟩, ?_⟩
  · intro _ tail
    cases tail
  · exact Int.le_refl 0
  · exact (by decide : (0 : Int) ≤ 18446744073709551615)
  · trivial

theorem afterPutOK : @kvstore::@example9#d.example.1@ := by
  have history := (headAdmitted Map.empty emptyBounded none (by simp)).2
  exact ⟨⟨⟨singletonOK 1 firstOK, history⟩, singletonValid 1 firstOK⟩, bareEmptyOK⟩

theorem undoDomain : @kvstore::@example9#d.example.2@ := by
  exact singletonValid 1 firstOK

def firstWrite : StoreFields := ⟨singleton 1, some (undoHead none)⟩

theorem firstRestore :
    sf_view (bareStore sf_empty_table) =
      sf_restore (sf_view firstWrite) (key (undoHead none)) none := by
  change contents sf_empty_table = Map.remove (contents (singleton 1)) [107]
  rw [emptyView, singletonView 1 firstOK]
  funext k
  by_cases eq : k = [107] <;> simp [Map.remove, Map.insert, Map.empty, eq]

theorem firstOrigin : sf_origin (bareStore sf_empty_table) = sf_origin firstWrite := by
  exact undo firstWrite (bareStore sf_empty_table) (undoHead none) rfl rfl firstRestore
    (headAdmitted _ (viewBounded firstWrite) none (by simp))

theorem undoResult : @kvstore::@example9#d.example.3@ := by
  have ok : (0 : Int) ≠ 1 := by decide
  exact ⟨emptyValid, (fun _ => ⟨rfl, firstRestore⟩), (fun bad => (ok bad).elim),
    firstOrigin, (fun _ => rfl), (fun bad => (ok bad).elim)⟩

theorem headDepth : @kvstore::@example9#d.refinement.1@ := by
  intros
  trivial

theorem firstValid : @kvstore::@example9#d.refinement.2@ := by
  intros
  exact singletonValid 1 firstOK

theorem undoneValid : @kvstore::@example9#d.refinement.3@ := by
  intros
  exact emptyValid

theorem tableKey : @kvstore::@example9#d.spec_wf.1@ := by
  exact keyAscii

theorem recordedKey : @kvstore::@example9#d.spec_wf.2@ := by
  intros
  exact keyAscii

theorem emptyUndoOK : @kvstore::@example10#d.example.1@ := by
  exact ⟨bareEmptyOK, bareEmptyOK⟩

theorem emptyUndoDomain : @kvstore::@example10#d.example.2@ := by
  exact emptyValid

theorem emptyUndoResult : @kvstore::@example10#d.example.3@ := by
  intro claimed
  have flag := claimed.2.1.1
  contradiction

theorem emptyBefore : @kvstore::@example10#d.refinement.1@ := by
  intros
  exact emptyValid

theorem emptyAfter : @kvstore::@example10#d.refinement.2@ := by
  intros
  exact emptyValid

run_cmd do
  checkNativeProofAxioms ``headAdmitted
  checkNativeProofAxioms ``afterPutOK
  checkNativeProofAxioms ``undoDomain
  checkNativeProofAxioms ``firstRestore
  checkNativeProofAxioms ``firstOrigin
  checkNativeProofAxioms ``undoResult
  checkNativeProofAxioms ``headDepth
  checkNativeProofAxioms ``firstValid
  checkNativeProofAxioms ``undoneValid
  checkNativeProofAxioms ``tableKey
  checkNativeProofAxioms ``recordedKey
  checkNativeProofAxioms ``emptyUndoOK
  checkNativeProofAxioms ``emptyUndoDomain
  checkNativeProofAxioms ``emptyUndoResult
  checkNativeProofAxioms ``emptyBefore
  checkNativeProofAxioms ``emptyAfter

end
end NativeProof.StoreOrigin.UndoExamples
