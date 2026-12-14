-- The map moves out of the store while the head is detached. Follow the
-- two moves independently, including the branch that puts the head back.
namespace NativeProof.StoreUndo
open MakotoPkg MakotoPkg.m_kvstore Makoto.V2

theorem detachValid : @kvstore::undo#s1.refinement.1@ := by
  iterate 7 intro
  intro valid _ _ _ _ _ _ detach
  rw [detach]
  exact valid

theorem emptyHead : @kvstore::undo#s4.assert.1@ := by
  iterate 9 intro
  intro empty _ _ _ _ write detach _ _ _ _ _
  rw [detach, write, empty]

theorem emptyMap : @kvstore::undo#s5.assert.1@ := by
  iterate 15 intro
  intro detach _ _ _ _ _ _
  rw [detach]

theorem emptyView : @kvstore::undo#s6.precondition.1@ := by
  iterate 22 intro
  intro same
  unfold sf_view
  rw [same]

theorem emptyHistory : @kvstore::undo#s6.precondition.2@ := by
  iterate 13 intro
  intro old _ _ _ read top _ absent empty _
  rw [top, read, old] at absent
  rw [empty]
  symm
  simpa using absent

-- The temporary empty table and the extracted original table are both valid.
theorem replacementValid : @kvstore::undo#s11.refinement.1@ := by
  iterate 37 intro
  intro fresh table _ _ _ write replaceMap
  rw [replaceMap, write, table]
  exact fresh.1

theorem originalValid : @kvstore::undo#s13.precondition.1@ := by
  iterate 18 intro
  intro valid _ _ _ _ _ _ detach
  iterate 16 intro
  intro old _ _ _ read table _
  rw [table, read, old, detach]
  exact valid

theorem restoredValid : @kvstore::undo#s16.refinement.1@ := by
  iterate 56 intro
  intro valid _ _ table _ _ restoreMap
  rw [restoreMap, table]
  exact valid

-- Failure preserves the original lookup function and the whole history.
theorem reattachValid : @kvstore::undo#s20.refinement.1@ := by
  iterate 66 intro
  intro store _ _ _ _ reattach
  rw [reattach]
  exact store.2

theorem reattachHead : @kvstore::undo#s21.assert.1@ := by
  iterate 32 intro
  intro old _ _ _ read top _ _ someHead _ _ _ node
  iterate 24 intro
  intro link _ reattach _
  rw [reattach, link, node, ← someHead, top, read, old]

theorem reattachView : @kvstore::undo#s22.precondition.1@ := by
  iterate 34 intro
  intro detach
  iterate 16 intro
  intro old _ _ _ read table _ _ _ _ preserved write call result
  intro restoreMap _ failed _ _ _ reattach _ _
  rw [result, call] at failed
  rw [table, read, old, detach] at preserved
  rw [reattach, restoreMap, write]
  exact preserved failed

theorem reattachHistory : @kvstore::undo#s22.precondition.2@ := by
  iterate 73 intro
  intro same
  exact same

-- Success extracts the saved tail. The overwritten link on the detached
-- node is empty, so there is no child left to compare with its depth.
theorem clearedLink : @kvstore::undo#s26.refinement.1@ := by
  iterate 70 intro
  intro empty _ _ _ _ write clearLink
  rw [clearLink, write, empty]
  exact True.intro

theorem poppedValid : @kvstore::undo#s28.refinement.1@ := by
  iterate 69 intro
  intro store
  iterate 9 intro
  intro pop
  rw [pop]
  exact store.2

theorem savedHead : @kvstore::undo#s29.precondition.1@ := by
  iterate 35 intro
  intro old _ _ _ read top _ _ someHead _ saved
  iterate 35 intro
  rw [top, read, old] at someHead
  rw [saved]
  exact someHead

theorem savedTail : @kvstore::undo#s29.precondition.2@ := by
  iterate 45 intro
  intro saved _ node
  iterate 27 intro
  intro tail _ _ read pop _
  rw [pop, read, tail, node, saved]

theorem savedView : @kvstore::undo#s29.precondition.3@ := by
  iterate 37 intro
  intro detach
  iterate 7 intro
  intro saved _ node _ _ _ _ _ _ old _ _ _ read table _ _ _ restored
  intro _ write call result restoreMap _ ok
  iterate 8 intro
  intro pop _
  rw [result, call] at ok
  rw [table, read, old, detach, node] at restored
  rw [pop, restoreMap, write, saved]
  exact restored ok

-- At the common exit each branch condition guards its own equations.
-- Resolve the two joins in order, first by history and then by call result.
theorem finalValid : @kvstore::undo#s34.refinement.1@ := by
  iterate 51 intro
  intro emptyValid _ _ _ branches
  iterate 31 intro
  intro outcomes _ _ _ _ errValid
  iterate 13 intro
  intro okValid _ _ _ restoreHead popHead _ _ _ skip finish _ _
  rcases branches with empty | full
  · rw [skip empty]
    exact emptyValid.2
  rw [finish full]
  rcases outcomes full with err | ok
  · rw [restoreHead full err]
    exact (errValid full err).2
  · rw [popHead full ok]
    exact (okValid full ok).2

theorem finalResult : @kvstore::undo#s34.postcondition.1@ := by
  iterate 48 intro
  intro old _ detach _ read top _ branches _ unchanged _ noEntry
  intro head _ _ _ node _ _ _ _ _ _ takeMap _ _ _ readMap table _
  intro _ _ success _ changeMap call restored writeMap _ outcomes
  iterate 7 intro
  intro errorResult outErr
  iterate 8 intro
  intro tailStore _ _ trueResult outOk restoreHead popHead joinErr
  intro joinOk after skip finish emptyResult nonemptyResult
  rw [← old, ← read, ← top]
  rcases branches with empty | full
  · have none := empty
    rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at none
    rw [none, skip empty, emptyResult empty, noEntry empty]
    exact ⟨rfl, by unfold sf_view; rw [unchanged empty]⟩
  rw [head full, nonemptyResult full, after full]
  rcases outcomes full with err | ok
  · rw [joinErr full err, outErr full err, errorResult full err]
    exact fun h => False.elim ((by decide : (1 : Int) ≠ 0) h)
  · rw [joinOk full ok, outOk full ok, trueResult full ok]
    rw [finish full, popHead full ok, tailStore full ok, writeMap full, changeMap full]
    rw [restored full, call full] at ok
    have view := success full ok
    rw [table full, readMap full, takeMap full, detach, node full] at view
    exact fun _ => ⟨rfl, view⟩

theorem errorView : @kvstore::undo#s34.postcondition.2@ := by
  iterate 50 intro
  intro detach _ _ _ _ branches _ _ _ noEntry
  iterate 11 intro
  intro takeMap _ _ _ readMap table _ _ _ _ unchanged changeMap call
  intro restored writeMap _ outcomes _ _ _ failedStore _ _ _ errorResult
  intro outErr
  iterate 11 intro
  intro trueResult outOk restoreHead popHead joinErr joinOk after
  intro skip finish emptyResult nonemptyResult
  intro failure
  rcases branches with empty | full
  · rw [emptyResult empty, noEntry empty] at failure
    exact False.elim ((by decide : (0 : Int) ≠ 1) failure)
  rw [nonemptyResult full, after full] at failure
  rcases outcomes full with err | ok
  · rw [finish full, restoreHead full err, failedStore full err, writeMap full, changeMap full]
    rw [restored full, call full] at err
    have view := unchanged full err
    rw [table full, readMap full, takeMap full, detach] at view
    exact view
  · rw [joinOk full ok, outOk full ok, trueResult full ok] at failure
    exact False.elim ((by decide : (0 : Int) ≠ 1) failure)

theorem finalOrigin : @kvstore::undo#s34.postcondition.3@ := by
  iterate 55 intro
  intro branches _ _ emptyOrigin
  iterate 28 intro
  intro outcomes _ _ _ _ _ _ errOrigin
  iterate 12 intro
  intro okOrigin _ _ restoreHead popHead _ _ _ skip finish _ _
  rcases branches with empty | full
  · rw [skip empty]
    exact emptyOrigin empty
  rw [finish full]
  rcases outcomes full with err | ok
  · rw [restoreHead full err]
    exact errOrigin full err
  · rw [popHead full ok]
    exact okOrigin full ok

theorem finalHistory : @kvstore::undo#s34.postcondition.4@ := by
  iterate 48 intro
  intro old _ _ _ read top _ branches noHead _ _ noEntry head _ _
  intro _ node
  iterate 22 intro
  intro outcomes
  iterate 7 intro
  intro errorResult outErr _ _ _ _ takeTail _ _ tail tailStore _
  intro _ trueResult outOk restoreHead popHead joinErr joinOk after
  intro skip finish emptyResult nonemptyResult
  intro success
  rw [← old, ← read, ← top]
  rcases branches with empty | full
  · have none := empty
    rw [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at none
    rw [none, skip empty]
    exact noHead empty
  rw [nonemptyResult full, after full] at success
  rcases outcomes full with err | ok
  · rw [joinErr full err, outErr full err, errorResult full err] at success
    exact False.elim ((by decide : (1 : Int) ≠ 0) success)
  · rw [head full, finish full, popHead full ok, tailStore full ok, tail full ok,
        takeTail full ok, node full]

theorem errorHistory : @kvstore::undo#s34.postcondition.5@ := by
  iterate 55 intro
  intro branches _ _ _ noEntry
  iterate 27 intro
  intro outcomes _ _ _ _ _ unchanged _ errorResult outErr
  iterate 11 intro
  intro trueResult outOk restoreHead popHead joinErr joinOk after
  intro skip finish emptyResult nonemptyResult
  intro failure
  rcases branches with empty | full
  · rw [emptyResult empty, noEntry empty] at failure
    exact False.elim ((by decide : (0 : Int) ≠ 1) failure)
  rw [nonemptyResult full, after full] at failure
  rcases outcomes full with err | ok
  · rw [finish full, restoreHead full err]
    exact unchanged full err
  · rw [joinOk full ok, outOk full ok, trueResult full ok] at failure
    exact False.elim ((by decide : (0 : Int) ≠ 1) failure)

run_cmd do
  checkNativeProofAxioms ``detachValid
  checkNativeProofAxioms ``emptyHead
  checkNativeProofAxioms ``emptyMap
  checkNativeProofAxioms ``emptyView
  checkNativeProofAxioms ``emptyHistory
  checkNativeProofAxioms ``replacementValid
  checkNativeProofAxioms ``originalValid
  checkNativeProofAxioms ``restoredValid
  checkNativeProofAxioms ``reattachValid
  checkNativeProofAxioms ``reattachHead
  checkNativeProofAxioms ``reattachView
  checkNativeProofAxioms ``reattachHistory
  checkNativeProofAxioms ``clearedLink
  checkNativeProofAxioms ``poppedValid
  checkNativeProofAxioms ``savedHead
  checkNativeProofAxioms ``savedTail
  checkNativeProofAxioms ``savedView
  checkNativeProofAxioms ``finalValid
  checkNativeProofAxioms ``finalResult
  checkNativeProofAxioms ``errorView
  checkNativeProofAxioms ``finalOrigin
  checkNativeProofAxioms ``finalHistory
  checkNativeProofAxioms ``errorHistory

end NativeProof.StoreUndo
