-- An empty or failed undo keeps both replay arguments. A successful
-- pop uses the replay equation for the actual head and its saved value.
namespace NativeProof.StorePopped
open MakotoPkg.m_kvstore Makoto.V2

theorem keptOrigin : @kvstore::kept_origin#d.lemma.1@ := by
  intro s t _ _ view history
  change sf_replay (sf_view t) t.f_undo = sf_replay (sf_view s) s.f_undo
  rw [view, history]

theorem poppedOrigin : @kvstore::popped_origin#d.lemma.1@ := by
  intro s t _ _ _ _ top tail restored step
  change sf_replay (sf_view t) t.f_undo = sf_replay (sf_view s) s.f_undo
  rw [top, step, restored, tail]

-- The successful call uses the same key and previous bytes as the
-- preceding write, whether that write replaced or inserted a value.
theorem recordedValue : @kvstore::recorded_entry#d.lemma.1@ := by
  intro _ _ _ history _ _ _ _ _ _ _ _ _ present recorded _ _
  cases history with
  | none => exact (present rfl).elim
  | some n =>
    dsimp only at recorded ⊢
    exact recorded.2

theorem recordedRestore : @kvstore::recorded_entry#d.lemma.2@ := by
  intro _ _ _ history _ _ _ _ _ _ _ _ _ present recorded restore ok
  cases history with
  | none => exact (present rfl).elim
  | some n =>
    dsimp only at recorded restore ⊢
    rw [← recorded.1.1]
    exact (restore ok).2

theorem restoredEntry : @kvstore::restored_entry#d.lemma.1@ := by
  intro _ _ prev after _ _ _ _ restored
  subst after
  cases prev <;> simp [sf_restore, Map.get, Map.insert, Map.remove,
    Set.contains, Map.dom, Map.contains]

theorem sameEntryAssert : @kvstore::same_entry#s1.assert.1@ := by
  intro prior after k prev _ _ _ _ _ _ before restored hit
  have old := StorePush.savedValue prior k prev (by cases prev <;> exact before)
  have new := StorePush.savedValue after k prev (by cases prev <;> exact restored)
  exact new.symm.trans (old.trans hit)

theorem sameEntryPresent : @kvstore::same_entry#d.lemma.1@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ preserved
  exact preserved

theorem sameEntryAbsent : @kvstore::same_entry#d.lemma.2@ := by
  intro prior after k prev _ _ _ _ _ _ before restored _ _ absent
  have old := StorePush.savedValue prior k prev (by cases prev <;> exact before)
  have new := StorePush.savedValue after k prev (by cases prev <;> exact restored)
  change ¬ (after k).isSome = true
  rw [new.symm.trans old]
  exact absent

-- Check every argument to recorded_entry, restored_entry and same_entry
-- at the sites where undo_restores_lookup uses them.
theorem nonempty : @kvstore::undo_restores_lookup#s0.precondition.1@ := by
  intros
  assumption

theorem head : @kvstore::undo_restores_lookup#s0.precondition.2@ := by
  intros
  assumption

theorem pop : @kvstore::undo_restores_lookup#s0.precondition.3@ := by
  intros
  assumption

theorem success : @kvstore::undo_restores_lookup#s0.precondition.4@ := by
  intros
  assumption

theorem restored : @kvstore::undo_restores_lookup#s2.precondition.1@ := by
  iterate 17 intro
  intro restore prev _
  rw [prev]
  exact restore

theorem originalLookup : @kvstore::undo_restores_lookup#s3.precondition.1@ := by
  iterate 16 intro
  intro saved _ prev _ _
  rw [prev]
  exact saved

theorem restoredLookup : @kvstore::undo_restores_lookup#s3.precondition.2@ := by
  intro _ _ _ _ _ _ prev
  iterate 13 intro
  intro seen
  cases prev <;> exact seen

-- Re-establish the public claims directly from the write and pop
-- contracts. No conclusion of the three helper calls is needed here.
private theorem restoredAt (prior current : StoreOrigin.Table) (k : List Int)
    (prev : Option (Vec Int))
    (saved : match prev with
      | some v => Map.get prior k = some v.elems
      | none => ¬ Set.contains (Map.dom prior) k = true) :
    sf_restore current k prev k = prior k := by
  have old := StorePush.savedValue prior k prev saved
  rw [← old]
  cases prev <;> simp [sf_restore, Map.insert, Map.remove]

theorem undoPresent : @kvstore::undo_restores_lookup#d.lemma.1@ := by
  intro prior current after k _ _ _ _ _ _ _ _ present recorded pop ok
  iterate 7 intro
  intro hit
  cases top : current.f_undo with
  | none => exact (present top).elim
  | some n =>
    rw [top] at recorded pop
    dsimp only at recorded pop
    have updated := (pop ok).2
    rw [recorded.1.1] at updated
    change sf_view after k = _
    rw [updated, restoredAt (sf_view prior) _ _ _ recorded.2]
    exact hit

theorem undoAbsent : @kvstore::undo_restores_lookup#d.lemma.2@ := by
  intro prior current after k _ _ _ _ _ _ _ _ present recorded pop ok
  iterate 7 intro
  intro miss
  cases top : current.f_undo with
  | none => exact (present top).elim
  | some n =>
    rw [top] at recorded pop
    dsimp only at recorded pop
    have updated := (pop ok).2
    rw [recorded.1.1] at updated
    change ¬ (sf_view after k).isSome = true
    rw [updated, restoredAt (sf_view prior) _ _ _ recorded.2]
    exact miss

run_cmd do
  checkNativeProofAxioms ``keptOrigin
  checkNativeProofAxioms ``poppedOrigin
  checkNativeProofAxioms ``recordedValue
  checkNativeProofAxioms ``recordedRestore
  checkNativeProofAxioms ``restoredEntry
  checkNativeProofAxioms ``sameEntryAssert
  checkNativeProofAxioms ``sameEntryPresent
  checkNativeProofAxioms ``sameEntryAbsent
  checkNativeProofAxioms ``nonempty
  checkNativeProofAxioms ``head
  checkNativeProofAxioms ``pop
  checkNativeProofAxioms ``success
  checkNativeProofAxioms ``restored
  checkNativeProofAxioms ``originalLookup
  checkNativeProofAxioms ``restoredLookup
  checkNativeProofAxioms ``restoredAt
  checkNativeProofAxioms ``undoPresent
  checkNativeProofAxioms ``undoAbsent

end NativeProof.StorePopped
