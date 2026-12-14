-- The empty store and the history installed by a successful write.
namespace NativeProof.StoreOriginWrites
open MakotoPkg.m_kvstore Makoto.V2

theorem replayZero : @kvstore::replay_zero#d.lemma.1@ := by
  have valid : StoreOrigin.admitted Map.empty none :=
    ⟨StoreOrigin.emptyBounded, by simp⟩
  unfold StoreOrigin.admitted at valid
  rw [sf_replay, dif_pos valid]

theorem pushedLookup : @kvstore::pushed_lookup#d.lemma.1@ := by
  intro _ history _ _ _ _ _ _ record key saved
  cases history with
  | none => exact record.elim
  | some n =>
    dsimp only at record ⊢
    refine ⟨⟨?_, record.1.2⟩, ?_⟩
    · rw [record.1.1.1, key]
    · rw [record.1.1.2]
      exact saved

-- Extract the actual head selected by pushed_origin. In particular,
-- the saved node used as a fallback cannot witness a missing head.
private theorem headFacts (s t : StoreOrigin.StoreFields) (saved n : StoreOrigin.Node)
    (present : t.f_undo ≠ none)
    (record : match t.f_undo with
      | some x => ((x.f_key = saved.f_key ∧ x.f_prev = saved.f_prev) ∧ x.f_rest = s.f_undo) ∧
          x.f_depth = saved.f_depth
      | none => False)
    (chosen : n = match t.f_undo with | some x => x | none => saved) :
    t.f_undo = some n ∧ (n.f_key = saved.f_key ∧ n.f_prev = saved.f_prev) ∧ n.f_rest = s.f_undo := by
  cases h : t.f_undo with
  | none => exact (present h).elim
  | some x =>
    simp only [h] at chosen record
    subst n
    exact ⟨rfl, record.1⟩

theorem headKey : @kvstore::pushed_origin#s1.assert.1@ := by
  intro s t saved _ n _ _ _ _ present record key _ chosen _
  have head := headFacts s t saved n present record chosen
  rw [head.2.1.1, key]

theorem headValue : @kvstore::pushed_origin#s2.assert.1@ := by
  intro s t saved _ n _ _ _ _ present record _ _ chosen _ _
  exact (headFacts s t saved n present record chosen).2.1.2

theorem popTop : @kvstore::pushed_origin#s3.precondition.1@ := by
  intro s t saved _ n _ _ _ _ present record _ _ chosen _ _ _
  exact (headFacts s t saved n present record chosen).1

theorem popTail : @kvstore::pushed_origin#s3.precondition.2@ := by
  intro s t saved _ n _ _ _ _ present record _ _ chosen _ _ _
  exact (headFacts s t saved n present record chosen).2.2.symm

theorem popView : @kvstore::pushed_origin#s3.precondition.3@ := by
  iterate 12 intro
  intro restored _ _ key prev
  rw [key, prev, restored]

-- Prove the original conclusion without using the final popped_origin
-- call. Replay is in its declared domain by the new store's invariant.
theorem pushedOrigin : @kvstore::pushed_origin#d.lemma.1@ := by
  intro s t saved _ n _ valid _ _ present record key restored chosen _ _ _ _
  have head := headFacts s t saved n present record chosen
  apply Eq.symm
  apply StoreOrigin.undo t s n head.1 head.2.2.symm _ ⟨StoreOrigin.viewBounded t, valid.1.2⟩
  unfold StoreOrigin.key
  rw [head.2.1.1, key, head.2.1.2, restored]

-- Each call site in inserted_origin uses the original saved lookup.
theorem lookupRecord : @kvstore::inserted_origin#s0.precondition.1@ := by
  intros
  assumption

theorem lookupKey : @kvstore::inserted_origin#s0.precondition.2@ := by
  intros
  assumption

theorem lookupValue : @kvstore::inserted_origin#s0.precondition.3@ := by
  intros
  assumption

theorem rollbackValue : @kvstore::inserted_origin#s1.precondition.1@ := by
  intros
  assumption

theorem nonempty : @kvstore::inserted_origin#s2.precondition.1@ := by
  intros
  assumption

theorem pushRecord : @kvstore::inserted_origin#s2.precondition.2@ := by
  intros
  assumption

theorem pushKey : @kvstore::inserted_origin#s2.precondition.3@ := by
  intros
  assumption

theorem pushRestore : @kvstore::inserted_origin#s2.precondition.4@ := by
  iterate 11 intro
  intro insert _ _ _ _ rollback
  rw [insert, rollback]

theorem insertedLookup : @kvstore::inserted_origin#d.lemma.1@ := by
  intros
  assumption

-- Use the actual insertion and the old key's optional value to prove
-- the identity of origins independently of the three helper conclusions.
theorem insertedOrigin : @kvstore::inserted_origin#d.lemma.2@ := by
  intro s t node k v _ valid _ _ _ present insert record key saved _ _ _
  cases top : t.f_undo with
  | none => exact (present top).elim
  | some n =>
    rw [top] at record
    dsimp only at record
    apply StoreOrigin.putOrDelete s t n top record.1.2
    · unfold StoreOrigin.key
      rw [record.1.1.1, key, record.1.1.2]
      exact StorePush.savedValue (sf_view s) k node.f_prev saved
    · unfold StoreOrigin.key
      rw [record.1.1.1, key]
      exact Or.inl ⟨v, insert⟩
    · exact ⟨StoreOrigin.viewBounded t, valid.1.2⟩

run_cmd do
  checkNativeProofAxioms ``replayZero
  checkNativeProofAxioms ``pushedLookup
  checkNativeProofAxioms ``headFacts
  checkNativeProofAxioms ``headKey
  checkNativeProofAxioms ``headValue
  checkNativeProofAxioms ``popTop
  checkNativeProofAxioms ``popTail
  checkNativeProofAxioms ``popView
  checkNativeProofAxioms ``pushedOrigin
  checkNativeProofAxioms ``lookupRecord
  checkNativeProofAxioms ``lookupKey
  checkNativeProofAxioms ``lookupValue
  checkNativeProofAxioms ``rollbackValue
  checkNativeProofAxioms ``nonempty
  checkNativeProofAxioms ``pushRecord
  checkNativeProofAxioms ``pushKey
  checkNativeProofAxioms ``pushRestore
  checkNativeProofAxioms ``insertedLookup
  checkNativeProofAxioms ``insertedOrigin

end NativeProof.StoreOriginWrites
