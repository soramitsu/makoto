-- The arguments to the history lemmas come from distinct calls. Track both
-- conversions of the key, the original map, and the node returned by allocation.
namespace NativeProof.StoreWriterSteps
open MakotoPkg MakotoPkg.m_kvstore Makoto.V2

theorem putUtf8Key : @kvstore::put#s6.precondition.1@ := by
  intros
  assumption

theorem putUtf8History : @kvstore::put#s12.precondition.1@ := by
  intros
  assumption

theorem deleteUtf8Key : @kvstore::delete#s6.precondition.1@ := by
  intros
  assumption

theorem deleteUtf8History : @kvstore::delete#s12.precondition.1@ := by
  intros
  assumption

theorem putLookupValid : @kvstore::put#s27.precondition.1@ := by
  intros
  assumption

theorem putLookup : @kvstore::put#s29.precondition.1@ := by
  intro _ key
  iterate 10 intro
  intro k
  iterate 29 intro
  intro convert kRead kTmp _ kOk kValue _ kStore
  iterate 22 intro
  intro lookup read result _
  have keyEq : m_string.sf_bytes k = key := by
    rw [kStore, kValue kOk]
    rw [kTmp, kRead] at kOk ⊢
    exact (convert.1 kOk).1
  rw [result, read, ← keyEq]
  exact lookup

theorem putUnlinked : @kvstore::put#s40.refinement.1@ := by
  iterate 89 intro
  intro empty _ make _
  rw [make, empty]
  exact True.intro

theorem deleteUnlinked : @kvstore::delete#s22.refinement.1@ := by
  iterate 56 intro
  intro empty _ make _
  rw [make, empty]
  exact True.intro

theorem putTemporary : @kvstore::put#s51.refinement.1@ := by
  iterate 118 intro
  intro newTable newTmp _ _ _ setTmp take
  rw [take, setTmp, newTmp]
  exact newTable.1

theorem putInput : @kvstore::put#s53.precondition.1@ := by
  iterate 47 intro
  intro initial
  iterate 75 intro
  intro old _ _ _ read table _
  rw [table, read, old]
  exact initial

theorem putUpdated : @kvstore::put#s56.refinement.1@ := by
  iterate 138 intro
  intro valid _ _ update _ _ _ write
  rw [write, update]
  exact valid

theorem deleteTemporary : @kvstore::delete#s32.refinement.1@ := by
  iterate 85 intro
  intro newTable newTmp _ _ _ setTmp take
  rw [take, setTmp, newTmp]
  exact newTable.1

theorem deleteInput : @kvstore::delete#s34.precondition.1@ := by
  iterate 35 intro
  intro initial
  iterate 54 intro
  intro old _ _ _ read table _
  rw [table, read, old]
  exact initial

theorem deleteUpdated : @kvstore::delete#s37.refinement.1@ := by
  iterate 105 intro
  intro valid _ update _ _ _ write
  rw [write, update]
  exact valid.1

theorem putErrorTag : @kvstore::put#s59.variant.1@ := by
  iterate 148 intro
  intro tag _ _ _
  rw [← tag]
  omega

theorem putPushValid : @kvstore::put#s67.refinement.1@ := by
  iterate 148 intro
  intro store _ _ _ _ _ _
  exact store.2

-- Allocation returned the node built with the previous depth and an empty tail.
theorem putPush : @kvstore::put#s67.precondition.1@ := by
  iterate 58 intro
  intro next depthRead depthTmp _ ok value _ depth
  iterate 44 intro
  intro empty _ make _ node _ _ boxed tmp present someBox _ payload
  intro _ unpack
  iterate 8 intro
  intro take
  iterate 13 intro
  intro write
  iterate 7 intro
  have allocated := someBox present
  rw [tmp] at allocated
  subst allocated
  rw [unpack, payload present, boxed, node, make, empty, write, take]
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [depth, value ok]
  rw [depthTmp, depthRead] at ok ⊢
  simpa only [if_pos ok] using next ok

theorem deletePrevValid : @kvstore::delete#s45.refinement.1@ := by
  iterate 81 intro
  intro empty _ make _ node _ _ boxed tmp present someBox _ payload
  intro _ unpack
  iterate 33 intro
  intro previous
  have allocated := someBox present
  rw [tmp] at allocated
  subst allocated
  rw [previous, unpack, payload present, boxed, node, make, empty]
  exact True.intro

theorem deletePushValid : @kvstore::delete#s47.refinement.1@ := by
  iterate 119 intro
  intro store
  iterate 14 intro
  exact store.2

theorem deletePush : @kvstore::delete#s47.precondition.1@ := by
  iterate 51 intro
  intro next depthRead depthTmp _ ok value _ depth
  iterate 23 intro
  intro empty _ make _ node _ _ boxed tmp present someBox _ payload
  intro _ unpack
  iterate 8 intro
  intro take
  iterate 12 intro
  intro write
  iterate 11 intro
  intro previous _ _ _
  have allocated := someBox present
  rw [tmp] at allocated
  subst allocated
  rw [previous, unpack, payload present, boxed, node, make, empty, write, take]
  refine ⟨rfl, ?_⟩
  dsimp only
  rw [depth, value ok]
  rw [depthTmp, depthRead] at ok ⊢
  simpa only [if_pos ok] using next ok

theorem putHasHead : @kvstore::put#s70.precondition.1@ := by
  iterate 162 intro
  intro present after _ _
  rw [after]
  exact present

theorem putView : @kvstore::put#s70.precondition.2@ := by
  intros
  assumption

theorem putHistory : @kvstore::put#s70.precondition.3@ := by
  iterate 136 intro
  intro take
  iterate 13 intro
  intro write _ _ _ _ _ saved _ _ _ _ push _ after _ _
  rw [after, saved]
  rw [write, take] at push
  exact push

theorem putRecordedKey : @kvstore::put#s70.precondition.4@ := by
  iterate 81 intro
  intro convert kRead kTmp _ kOk kValue _ kStore
  iterate 26 intro
  intro make _ node _ _ boxed tmp present someBox _ payload _ unpack
  iterate 28 intro
  intro saved
  iterate 9 intro
  have allocated := someBox present
  rw [tmp] at allocated
  subst allocated
  rw [saved, unpack, payload present, boxed, node, make]
  dsimp only
  rw [kStore, kValue kOk]
  rw [kTmp, kRead] at kOk ⊢
  exact (convert.1 kOk).1

theorem putSavedValue : @kvstore::put#s70.precondition.5@ := by
  iterate 105 intro
  intro lookup read _ ok extract _ prev _ _ _ make _ node _ _ boxed
  intro tmp present someBox _ payload _ unpack
  iterate 28 intro
  intro saved
  iterate 9 intro
  have allocated := someBox present
  rw [tmp] at allocated
  subst allocated
  rw [saved, unpack, payload present, boxed, node, make]
  dsimp only
  rw [prev, extract ok]
  rw [read] at ok ⊢
  simpa only [if_pos ok] using lookup ok

theorem deleteHistory : @kvstore::delete#s48.precondition.1@ := by
  iterate 107 intro
  intro take
  iterate 12 intro
  intro write
  iterate 13 intro
  intro saved _ _ _ _ push _ after
  rw [after, saved]
  rw [write, take] at push
  exact push

theorem deleteRecordedKey : @kvstore::delete#s48.precondition.2@ := by
  iterate 73 intro
  intro convert kRead kTmp _ kOk kValue _ kStore _ _ _ _ _ make _
  intro node _ _ boxed tmp present someBox _ payload _ unpack
  iterate 33 intro
  intro previous _ saved
  iterate 7 intro
  have allocated := someBox present
  rw [tmp] at allocated
  subst allocated
  rw [saved, previous, unpack, payload present, boxed, node, make]
  dsimp only
  rw [kStore, kValue kOk]
  rw [kTmp, kRead] at kOk ⊢
  exact (convert.1 kOk).1

theorem deleteSavedValue : @kvstore::delete#s48.precondition.3@ := by
  intro _ key
  iterate 9 intro
  intro k
  iterate 21 intro
  intro removed
  iterate 29 intro
  intro convert kRead kTmp _ kOk kValue _ kStore
  iterate 34 intro
  intro old _ _ _ read table _ _ _ _ lookup _ found prev
  iterate 13 intro
  intro previous _ saved
  iterate 7 intro
  have keyEq : m_string.sf_bytes k = key := by
    rw [kStore, kValue kOk]
    rw [kTmp, kRead] at kOk ⊢
    exact (convert.1 kOk).1
  rw [saved, previous]
  dsimp only
  rw [prev, found, ← keyEq]
  rw [table, read, old] at lookup
  cases removed <;> exact lookup

theorem deleteRollbackInput : @kvstore::delete#s49.precondition.1@ := by
  intro _ key
  iterate 9 intro
  intro k
  iterate 21 intro
  intro removed
  iterate 29 intro
  intro convert kRead kTmp _ kOk kValue _ kStore
  iterate 34 intro
  intro old _ _ _ read table _ _ _ _ lookup _ found prev
  iterate 13 intro
  intro previous _ saved
  iterate 8 intro
  have keyEq : m_string.sf_bytes k = key := by
    rw [kStore, kValue kOk]
    rw [kTmp, kRead] at kOk ⊢
    exact (convert.1 kOk).1
  rw [saved, previous]
  dsimp only
  rw [prev, found, ← keyEq]
  rw [table, read, old] at lookup
  cases removed <;> exact lookup

theorem deleteHasHead : @kvstore::delete#s50.precondition.1@ := by
  iterate 140 intro
  intro present after _ _
  rw [after]
  exact present

theorem deletePushedHistory : @kvstore::delete#s50.precondition.2@ := by
  iterate 107 intro
  intro take
  iterate 12 intro
  intro write
  iterate 13 intro
  intro saved _ _ _ _ push _ after _ _
  rw [after, saved]
  rw [write, take] at push
  exact push

theorem deletePushedKey : @kvstore::delete#s50.precondition.3@ := by
  iterate 73 intro
  intro convert kRead kTmp _ kOk kValue _ kStore _ _ _ _ _ make _
  intro node _ _ boxed tmp present someBox _ payload _ unpack
  iterate 33 intro
  intro previous _ saved
  iterate 9 intro
  have allocated := someBox present
  rw [tmp] at allocated
  subst allocated
  rw [saved, previous, unpack, payload present, boxed, node, make]
  dsimp only
  rw [kStore, kValue kOk]
  rw [kTmp, kRead] at kOk ⊢
  exact (convert.1 kOk).1

theorem deleteRollback : @kvstore::delete#s50.precondition.4@ := by
  intro _ key
  iterate 9 intro
  intro k
  iterate 51 intro
  intro convert kRead kTmp _ kOk kValue _ kStore
  iterate 34 intro
  intro old _ _ _ read table _ _ _ valid _ update _ _ _ write
  iterate 17 intro
  intro same _ _ after _ rollback
  have keyEq : m_string.sf_bytes k = key := by
    rw [kStore, kValue kOk]
    rw [kTmp, kRead] at kOk ⊢
    exact (convert.1 kOk).1
  rw [table, read, old] at valid
  rw [after, same, write, update]
  unfold sf_view
  rw [valid.2]
  rw [← keyEq] at rollback ⊢
  exact rollback

run_cmd do
  checkNativeProofAxioms ``putUtf8Key
  checkNativeProofAxioms ``putUtf8History
  checkNativeProofAxioms ``deleteUtf8Key
  checkNativeProofAxioms ``deleteUtf8History
  checkNativeProofAxioms ``putLookupValid
  checkNativeProofAxioms ``putLookup
  checkNativeProofAxioms ``putUnlinked
  checkNativeProofAxioms ``deleteUnlinked
  checkNativeProofAxioms ``putTemporary
  checkNativeProofAxioms ``putInput
  checkNativeProofAxioms ``putUpdated
  checkNativeProofAxioms ``deleteTemporary
  checkNativeProofAxioms ``deleteInput
  checkNativeProofAxioms ``deleteUpdated
  checkNativeProofAxioms ``putErrorTag
  checkNativeProofAxioms ``putPushValid
  checkNativeProofAxioms ``putPush
  checkNativeProofAxioms ``deletePrevValid
  checkNativeProofAxioms ``deletePushValid
  checkNativeProofAxioms ``deletePush
  checkNativeProofAxioms ``putHasHead
  checkNativeProofAxioms ``putView
  checkNativeProofAxioms ``putHistory
  checkNativeProofAxioms ``putRecordedKey
  checkNativeProofAxioms ``putSavedValue
  checkNativeProofAxioms ``deleteHistory
  checkNativeProofAxioms ``deleteRecordedKey
  checkNativeProofAxioms ``deleteSavedValue
  checkNativeProofAxioms ``deleteRollbackInput
  checkNativeProofAxioms ``deleteHasHead
  checkNativeProofAxioms ``deletePushedHistory
  checkNativeProofAxioms ``deletePushedKey
  checkNativeProofAxioms ``deleteRollback

end NativeProof.StoreWriterSteps
