-- The caller keeps both snapshots because a failed first put leaves
-- no value to recover. Use the original Ukehi terms at every call site.
namespace NativeProof.StoreCallerUndo
open MakotoPkg.m_kvstore Makoto.V2

theorem firstDomain : @main::undo_restores_the_previous_view#s3.refinement.1@ := by
  iterate 10 intro
  intro valid _ _
  exact valid.2

theorem firstKey : @main::undo_restores_the_previous_view#s3.precondition.1@ := by
  iterate 13 intro
  exact StoreOrigin.PublicExamples.keyAscii

theorem secondDomain : @main::undo_restores_the_previous_view#s7.refinement.1@ := by
  iterate 21 intro
  intro valid
  iterate 6 intro
  intro write
  iterate 6 intro
  rw [write]
  exact valid

theorem secondKey : @main::undo_restores_the_previous_view#s7.precondition.1@ := by
  iterate 35 intro
  exact StoreOrigin.PublicExamples.keyAscii

theorem secondInserted : @main::undo_restores_the_previous_view#s10.precondition.1@ := by
  iterate 38 intro
  intro previous _ _ _ put
  iterate 5 intro
  intro write read second ok
  rw [second, read] at ok
  rw [write, previous]
  exact put ok

theorem undoDomain : @main::undo_restores_the_previous_view#s13.refinement.1@ := by
  iterate 43 intro
  intro valid
  iterate 6 intro
  intro write
  iterate 8 intro
  rw [write]
  exact valid

-- A successful second write rules out the empty stack branch of undo.
-- The returned flag comes from the result payload on this path.
theorem undoDidPop : @main::undo_restores_the_previous_view#s17.assert.1@ := by
  iterate 53 intro
  intro pushed _ _ _ write read second ok
  iterate 7 intro
  intro undo
  iterate 5 intro
  intro taken restored _ success flag
  rw [second, read] at ok
  have nonempty := pushed ok
  rw [← write] at nonempty
  rw [restored, taken] at success flag
  split at undo
  · rw [flag, (undo success).1]
    rfl
  · contradiction

-- The first put may have failed. Keep both implications when invoking
-- previous_lookup on the snapshot taken before the second write.
theorem initialEmpty : @main::undo_restores_the_previous_view#s18.precondition.1@ := by
  iterate 27 intro
  intro empty _ read store _ initial
  iterate 47 intro
  rw [initial, store, read]
  exact empty.1

theorem firstInserted : @main::undo_restores_the_previous_view#s18.precondition.2@ := by
  iterate 32 intro
  intro initial _ _ _ put
  iterate 5 intro
  intro write read first _ _ previous
  iterate 32 intro
  rw [first, read, previous, write, initial]
  exact put

theorem firstUnchanged : @main::undo_restores_the_previous_view#s18.precondition.3@ := by
  iterate 32 intro
  intro initial _ _ _ _ failed _ _ _ _ write read first _ _ previous
  iterate 32 intro
  rw [first, read, previous, write, initial]
  exact failed

theorem snapshot : @main::undo_restores_the_previous_view#s18.precondition.4@ := by
  iterate 80 intro
  rfl

-- The two saved store values and the result copied before matching
-- must satisfy all four premises of undo_restores_lookup.
theorem hasHistory : @main::undo_restores_the_previous_view#s19.precondition.1@ := by
  iterate 53 intro
  intro pushed _ _ _ write read second ok _ current
  iterate 18 intro
  rw [second, read] at ok
  rw [current, write]
  exact pushed ok

theorem savedEntry : @main::undo_restores_the_previous_view#s19.precondition.2@ := by
  iterate 45 intro
  intro prior
  iterate 9 intro
  intro recorded _ write read second ok _ current
  iterate 18 intro
  rw [second, read] at ok
  rw [current, write, prior]
  exact recorded ok

theorem undoContract : @main::undo_restores_the_previous_view#s19.precondition.3@ := by
  iterate 62 intro
  intro current
  iterate 5 intro
  intro undo _ _ _ _ write read restored result _ _ _ _
  rw [current, write, result, restored, read]
  exact undo

theorem undoSucceeded : @main::undo_restores_the_previous_view#s19.precondition.4@ := by
  iterate 76 intro
  intro result ok _ _ _
  rw [result]
  exact ok

-- Transfer either the value or the absence from the prior snapshot.
theorem restoredLookup : @main::undo_restores_the_previous_view#s20.assert.1@ := by
  iterate 45 intro
  intro prior _ previous
  iterate 32 intro
  intro lookup hit miss
  rw [prior] at hit miss
  rw [previous] at lookup
  exact ⟨fun ok => hit (lookup.1 ok),
    fun notOk => ⟨fun err => miss ((lookup.2 notOk).1 err), (lookup.2 notOk).2⟩⟩

-- A failed undo keeps the second value. Check the assertion directly
-- from that branch of the undo contract and the earlier lookup.
theorem undoErrorView : @main::undo_restores_the_previous_view#s21.precondition.1@ := by
  iterate 63 intro
  intro current _ _ _ _ failed _ _ _ write read restored _ err
  rw [restored, read] at err
  rw [write, current]
  exact failed err

theorem undoErrorSnapshot : @main::undo_restores_the_previous_view#s21.precondition.2@ := by
  iterate 60 intro
  intro lookup _ _ current
  iterate 13 intro
  rw [current]
  exact lookup.1

theorem undoErrorLookup : @main::undo_restores_the_previous_view#s22.assert.1@ := by
  iterate 60 intro
  intro lookup
  iterate 7 intro
  intro failed _ _ _ write read restored _ err _
  rw [restored, read] at err
  rw [write, failed err]
  exact lookup.1

-- A failed second put takes a different path, without calling undo.
theorem beforeFailure : @main::undo_restores_the_previous_view#s23.precondition.1@ := by
  iterate 18 intro
  intro empty _ read store _ initial
  iterate 28 intro
  rw [initial, store, read]
  exact empty.1

theorem failureAfterInsert : @main::undo_restores_the_previous_view#s23.precondition.2@ := by
  iterate 23 intro
  intro initial _ _ _ put
  iterate 5 intro
  intro write read first _ _ previous
  iterate 13 intro
  rw [first, read, previous, write, initial]
  exact put

theorem failureAfterError : @main::undo_restores_the_previous_view#s23.precondition.3@ := by
  iterate 23 intro
  intro initial _ _ _ _ failed _ _ _ _ write read first _ _ previous
  iterate 13 intro
  rw [first, read, previous, write, initial]
  exact failed

theorem failedSecondView : @main::undo_restores_the_previous_view#s23.precondition.4@ := by
  iterate 38 intro
  intro previous _ _ _ _ failed _ _ _ _ write read second err
  rw [second, read] at err
  rw [write, previous]
  exact failed err

-- Derive the assertion again from the two put contracts, independently
-- of the last previous_lookup call. The result type has just two cases.
theorem failedSecondLookup : @main::undo_restores_the_previous_view#s24.assert.1@ := by
  iterate 8 intro
  intro original
  iterate 9 intro
  intro empty _ tmp store
  iterate 5 intro
  intro insert unchanged _ _ _ _ write read first
  iterate 7 intro
  intro failed _ _ _ _ next take second err _
  rw [second, take] at err
  rw [next, failed err, write]
  constructor
  · intro ok
    rw [first, read] at ok
    rw [insert ok]
    simp [Map.get, Map.insert]
  · intro notOk
    constructor
    · intro bad
      rw [first, read] at bad
      rw [unchanged bad, store, tmp, empty.1]
      simp [Set.contains, Map.dom, Map.contains, Map.empty]
    · intro notErr
      cases original with
      | v_Ok _ => exact notOk rfl
      | v_Err _ => exact notErr rfl

run_cmd do
  checkNativeProofAxioms ``firstDomain
  checkNativeProofAxioms ``firstKey
  checkNativeProofAxioms ``secondDomain
  checkNativeProofAxioms ``secondKey
  checkNativeProofAxioms ``secondInserted
  checkNativeProofAxioms ``undoDomain
  checkNativeProofAxioms ``undoDidPop
  checkNativeProofAxioms ``initialEmpty
  checkNativeProofAxioms ``firstInserted
  checkNativeProofAxioms ``firstUnchanged
  checkNativeProofAxioms ``snapshot
  checkNativeProofAxioms ``hasHistory
  checkNativeProofAxioms ``savedEntry
  checkNativeProofAxioms ``undoContract
  checkNativeProofAxioms ``undoSucceeded
  checkNativeProofAxioms ``restoredLookup
  checkNativeProofAxioms ``undoErrorView
  checkNativeProofAxioms ``undoErrorSnapshot
  checkNativeProofAxioms ``undoErrorLookup
  checkNativeProofAxioms ``beforeFailure
  checkNativeProofAxioms ``failureAfterInsert
  checkNativeProofAxioms ``failureAfterError
  checkNativeProofAxioms ``failedSecondView
  checkNativeProofAxioms ``failedSecondLookup

end NativeProof.StoreCallerUndo
