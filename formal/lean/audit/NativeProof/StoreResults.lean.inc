-- These goals have the original store, call results and path conditions.
-- Skip irrelevant parameters by position and name the equations used below.
namespace NativeProof.StoreResults
open MakotoPkg MakotoPkg.m_kvstore Makoto.V2

theorem failedPut : @kvstore::failed_put#d.lemma.1@ := by
  intro _ _ result
  rw [result]
  exact (by decide : (1 : Int) ≠ 0)

theorem successfulPut : @kvstore::successful_put#d.lemma.1@ := by
  intro _ result
  rw [result]
  exact (by decide : (0 : Int) ≠ 1)

theorem deleteOk : @kvstore::delete_result#d.lemma.1@ := by
  iterate 8 intro
  intro result _ _
  rw [result]
  exact (by decide : (0 : Int) ≠ 1)

theorem deleteResult : @kvstore::delete_result#d.lemma.2@ := by
  iterate 8 intro
  intro result removed flag
  rw [result]
  exact ⟨fun _ => ⟨removed, flag⟩, fun impossible => (impossible rfl).elim⟩

-- For a failed insertion the call contract preserves the view. The only
-- store updates move the table, so history and origin are unchanged.
theorem failureResult : @kvstore::put#s62.precondition.1@ := by
  intros
  assumption

theorem failureValid : @kvstore::put#s65.refinement.1@ := by
  iterate 141 intro
  intro valid _ _ write _ _ _ store
  iterate 9 intro
  rw [store, write]
  exact valid

theorem failureInsert : @kvstore::put#s65.postcondition.1@ := by
  iterate 157 intro
  intro failed
  intro success
  exact (failed success).elim

theorem failureView : @kvstore::put#s65.postcondition.2@ := by
  iterate 132 intro
  intro old _ _ _ tmp take _ _ _ _ call _ write read
  intro inserted _ store
  intro _ _ _ _ _ failed _ _ _
  intro _
  rw [inserted, read] at failed
  rw [take, tmp, old] at call
  have same := (call.2 (by rw [failed]; decide)).1 failed
  rw [store, write]
  exact same

theorem failurePresent : @kvstore::put#s65.postcondition.3@ := by
  iterate 157 intro
  intro failed
  intro success
  exact (failed success).elim

theorem failureOrigin : @kvstore::put#s65.postcondition.4@ := by
  iterate 132 intro
  intro old _ replace _ tmp take _ _ _ _ call _ write read
  intro inserted _ store
  intro _ _ _ _ _ failed _ _ _
  rw [inserted, read] at failed
  rw [take, tmp, old] at call
  have same := (call.2 (by rw [failed]; decide)).1 failed
  rw [store, write, replace]
  unfold sf_origin
  dsimp only
  rw [same]

theorem failureEntry : @kvstore::put#s65.postcondition.5@ := by
  iterate 157 intro
  intro failed
  intro success
  exact (failed success).elim

theorem failureHistory : @kvstore::put#s65.postcondition.6@ := by
  iterate 134 intro
  intro replace
  iterate 13 intro
  intro store
  iterate 9 intro
  intro _
  rw [store, replace]

-- The successful insertion writes bytes obtained from both copy calls.
theorem insertionView : @kvstore::put#s69.assert.1@ := by
  intro _ key val
  iterate 9 intro
  intro k
  iterate 9 intro
  intro v
  iterate 48 intro
  intro convert kRead kTmp _ kOk kValue _ kStore
  iterate 12 intro
  intro copy vRead vTmp _ vOk vValue _ vStore
  iterate 35 intro
  intro old _ _ _ tmp take _ _ _ _ call _ write read
  intro inserted _ store _ tag _ _ ok _ _ _ _ view _ _ out _
  have keyEq : m_string.sf_bytes k = key := by
    rw [kStore, kValue kOk]
    rw [kTmp, kRead] at kOk ⊢
    exact (convert.1 kOk).1
  have valEq : v.elems = val := by
    rw [vStore, vValue vOk]
    rw [vTmp, vRead] at vOk ⊢
    simpa only [if_pos vOk] using copy vOk
  rw [tag, inserted, read] at ok
  rw [take, tmp, old] at call
  rw [out, view, store, write, ← keyEq, ← valEq]
  exact call.1 ok

theorem successResult : @kvstore::put#s71.precondition.1@ := by
  intros
  assumption

theorem successValid : @kvstore::put#s73.refinement.1@ := by
  iterate 159 intro
  intro valid _ _ _ out
  intro _ _ _ _ _
  rw [out]
  exact valid

theorem successView : @kvstore::put#s73.postcondition.1@ := by
  intros
  assumption

theorem successErrorView : @kvstore::put#s73.postcondition.2@ := by
  iterate 168 intro
  intro success
  intro failed
  exact (success failed).elim

theorem successPresent : @kvstore::put#s73.postcondition.3@ := by
  iterate 162 intro
  intro present out
  intro _ _ _ _ _
  intro _
  rw [out]
  exact present

theorem successOrigin : @kvstore::put#s73.postcondition.4@ := by
  intros
  assumption

theorem successEntry : @kvstore::put#s73.postcondition.5@ := by
  intros
  assumption

theorem successErrorHistory : @kvstore::put#s73.postcondition.6@ := by
  iterate 168 intro
  intro success
  intro failed
  exact (success failed).elim

-- Resolve the deletion flag against the prior lookup before consuming
-- the delete_result contract at the successful return.
theorem wasPresent : @kvstore::delete#s43.assert.1@ := by
  intro s key
  iterate 9 intro
  intro k
  iterate 21 intro
  intro result
  intro _ _ _ _ _ tag
  iterate 19 intro
  intro convert kRead kTmp _ kOk kValue _ kStore
  iterate 34 intro
  intro old _ _ _ tmp take _ _ _ _ lookup _ read prev
  intro _ _ _ disc _ _ _ yes no hit miss was
  have keyEq : m_string.sf_bytes k = key := by
    rw [kStore, kValue kOk]
    rw [kTmp, kRead] at kOk ⊢
    exact (convert.1 kOk).1
  rw [take, tmp, old] at lookup
  rw [was, ← keyEq]
  rw [prev, read] at disc
  cases result with
  | none =>
    have absent : tag ≠ 1 := by simp at disc; omega
    rw [miss absent, no absent]
    exact ⟨fun h => ((by decide : false ≠ true) h).elim, fun h => (lookup h).elim⟩
  | some v =>
    have found : tag = 1 := by simpa using disc
    rw [hit found, yes found]
    change sf_view s (m_string.sf_bytes k) = some v.elems at lookup
    simp [Set.contains, Map.dom, Map.contains, lookup]

theorem deletionResult : @kvstore::delete#s52.precondition.1@ := by
  intros
  assumption

theorem deletionView : @kvstore::delete#s52.precondition.2@ := by
  intro _ key
  iterate 9 intro
  intro k
  iterate 52 intro
  intro convert kRead kTmp _ kOk kValue _ kStore
  iterate 34 intro
  intro old _ _ _ tmp take _ _ _ removed _ write
  intro _ _ _ store
  iterate 17 intro
  intro view _ _ out _ _ _ _
  have keyEq : m_string.sf_bytes k = key := by
    rw [kStore, kValue kOk]
    rw [kTmp, kRead] at kOk ⊢
    exact (convert.1 kOk).1
  rw [take, tmp, old] at removed
  rw [out, view, store, write, ← keyEq]
  exact removed.2

theorem deletionFlag : @kvstore::delete#s52.precondition.3@ := by
  intros
  assumption

theorem deletionValid : @kvstore::delete#s54.refinement.1@ := by
  iterate 138 intro
  intro valid _ _ _ out
  intro _ _ _ _ _ _
  rw [out]
  exact valid

-- Recover the key bytes from the first copy. Follow the map through
-- mem_replace, remove, the field assignment and push_node. The final
-- delete_result implication is unused.
theorem deletionSuccess : @kvstore::delete#s54.postcondition.1@ := by
  iterate 64 intro
  intro copied copy alias _ ok unwrap _ key
  iterate 34 intro
  intro takeMap _ _ _ loadMap startMap _ _ _ removed _ updated _ _ _ stored
  iterate 10 intro
  intro was _ _ _ _ _ _ kept _ _ receiver _ _ _ returned _ finalResult
  clear finalResult
  rw [alias, copy] at ok unwrap
  have step := removed.2
  rw [startMap, loadMap, takeMap, key, unwrap ok] at step
  unfold m_string.sf_0737472696e673a3a537472696e673a3a76696577 at step
  rw [(copied.1 ok).1] at step
  rw [returned]
  refine ⟨fun _ => ⟨?_, was⟩, fun bad => (bad rfl).elim⟩
  rw [receiver, kept, stored, updated]
  exact step

theorem deletionOrigin : @kvstore::delete#s54.postcondition.2@ := by
  intros
  assumption

theorem deletionHistory : @kvstore::delete#s54.postcondition.3@ := by
  intros
  assumption

theorem deletionErrorHistory : @kvstore::delete#s54.postcondition.4@ := by
  iterate 147 intro
  intro success _
  intro failed
  exact (success failed).elim

run_cmd do
  checkNativeProofAxioms ``failedPut
  checkNativeProofAxioms ``successfulPut
  checkNativeProofAxioms ``deleteOk
  checkNativeProofAxioms ``deleteResult
  checkNativeProofAxioms ``failureResult
  checkNativeProofAxioms ``failureValid
  checkNativeProofAxioms ``failureInsert
  checkNativeProofAxioms ``failureView
  checkNativeProofAxioms ``failurePresent
  checkNativeProofAxioms ``failureOrigin
  checkNativeProofAxioms ``failureEntry
  checkNativeProofAxioms ``failureHistory
  checkNativeProofAxioms ``insertionView
  checkNativeProofAxioms ``successResult
  checkNativeProofAxioms ``successValid
  checkNativeProofAxioms ``successView
  checkNativeProofAxioms ``successErrorView
  checkNativeProofAxioms ``successPresent
  checkNativeProofAxioms ``successOrigin
  checkNativeProofAxioms ``successEntry
  checkNativeProofAxioms ``successErrorHistory
  checkNativeProofAxioms ``wasPresent
  checkNativeProofAxioms ``deletionResult
  checkNativeProofAxioms ``deletionView
  checkNativeProofAxioms ``deletionFlag
  checkNativeProofAxioms ``deletionValid
  checkNativeProofAxioms ``deletionSuccess
  checkNativeProofAxioms ``deletionOrigin
  checkNativeProofAxioms ``deletionHistory
  checkNativeProofAxioms ``deletionErrorHistory

end NativeProof.StoreResults
