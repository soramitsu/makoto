-- The theorem types are emitted by Ukehi for the actual history helpers.
namespace NativeProof.StorePush
open MakotoPkg.m_kvstore
noncomputable section

theorem terminationGoal : @replay#d.termination.1@ := by
  intro m u n table history _ branch _
  exact MakotoPkg.replayEdge m u ⟨table, history⟩ n branch

-- Construct the precise domain for replay on a present node. The
-- constructor equation identifies its payload with the guarded value.
theorem replayOne : @replay_one#d.lemma.1@ := by
  intro m n table node
  apply NativeProof.StoreOrigin.step m n
  refine ⟨table, ?_⟩
  intro x branch
  cases branch
  exact node

-- Translate the actual saved-lookup premise, including the absent-key
-- case, into the equality used by the extensional restoration proof.
theorem savedValue (m : NativeProof.StoreOrigin.Table) (k : List Int)
    (prev : Option (Makoto.V2.Vec Int))
    (saved : match prev with
      | some x => Makoto.V2.Map.get m k = some x.elems
      | none => ¬ Makoto.V2.Set.contains (Makoto.V2.Map.dom m) k = true) :
    prev.map Makoto.V2.Vec.elems = m k := by
  cases prev with
  | some x => exact Eq.symm saved
  | none =>
    change none = m k
    cases lookup : m k with
    | none => rfl
    | some v =>
      exfalso
      apply saved
      simp [Makoto.V2.Set.contains, Makoto.V2.Map.dom, Makoto.V2.Map.contains, lookup]

theorem rollbackInsert : @rollback_insert#d.lemma.1@ := by
  intro m k v prev _ _ _ _ saved
  apply NativeProof.StoreOrigin.restore m _ k prev
  · apply savedValue
    cases prev <;> exact saved
  intro j different
  simp [Makoto.V2.Map.insert, different]

theorem rollbackDelete : @rollback_delete#d.lemma.1@ := by
  intro m k prev _ _ _ saved
  apply NativeProof.StoreOrigin.restore m _ k prev
  · apply savedValue
    cases prev <;> exact saved
  intro j different
  simp [Makoto.V2.Map.remove, different]

theorem depthSpec : @next_depth#d.spec_wf.1@ := by
  intro _ _ _ _ ok err
  omega

theorem depthVariant : @next_depth#s2.variant.1@ := by
  intro _ _ _ tag _ _ present
  split at tag
  · assumption
  · omega

theorem depthOverflow : @next_depth#s9.overflow.1@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ first _ test branch second bounds
  rw [test, first] at branch
  simp only [decide_eq_false_iff_not] at branch
  rw [second] at bounds ⊢
  omega

theorem depthResult : @next_depth#s13.postcondition.1@ := by
  intro u tag _ full _ _ _ _ _ _ _ _ _
  intro _ discr _ _ _ _ _ _ _ branches _ err _ read _ inc _ ok _ onErr onOk present _ empty _ yes no success
  rw [if_pos success]
  cases u with
  | none =>
    have absent : tag ≠ 1 := by simp at discr; omega
    rw [no absent, empty absent]
    rfl
  | some n =>
    have found : tag = 1 := by simpa using discr
    rcases branches found with over | room
    · rw [yes found, present found, onErr found over, err found over] at success
      change (1 : Int) = 0 at success
      contradiction
    · rw [yes found, present found, onOk found room, ok found room, inc found room, read found room]
      rfl

-- mem_replace returns precisely the old history. Its top has a strictly
-- smaller depth than the new node, even when the table itself is unchanged.
theorem beforeLink : @push_node#s4.assert.1@ := by
  intro s b node _ _ _ _ _ rest
  intro _ _ _ pre init _ _ _ _ _ old _ _ _ moved saved _
  cases rest with
  | none => trivial
  | some r =>
    have link : s.f_undo = some r := (saved.trans (moved.trans old)).symm
    change r.f_depth < node.f_depth
    rw [init, pre.2, link]
    change r.f_depth < r.f_depth + 1
    omega

theorem linkInvariant : @push_node#s6.refinement.1@ := by
  intro _ _ _ _ _ _ _ _ rest _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ smaller update
  rw [update]
  cases rest <;> exact smaller

theorem unchangedView : @push_node#s10.postcondition.1@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ first _ _ _ _ _ _ _ _ _ last _
  rw [last, first]
  rfl

theorem linkedFields : @push_node#s10.postcondition.2@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ init _ _ _ _ _ old _ _ _ moved saved _ _ update _ wrap _ last _
  rw [last, wrap, update, saved, moved, old, init]
  exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

theorem nonempty : @push_node#s10.postcondition.3@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wrap _ last _
  rw [last, wrap]
  exact Option.some_ne_none _

-- Taking and replacing the head both leave the table unchanged.
theorem validAfterTake : @push_node#s2.refinement.1@ := by
  intro _ _ _ _ _ _ _ _
  intro _ _ table _ _ _ _ _ _ _ _ _ take
  rw [take]
  exact table

theorem validAfterPush : @push_node#s9.refinement.1@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ table _ _ _ _ _ _ _ _ _ take _ _ _ _ _ _ _ _ _ push
  rw [push, take]
  exact table

theorem validStore : @push_node#s10.refinement.1@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ valid
  exact valid.2

run_cmd do
  checkNativeProofAxioms ``terminationGoal
  checkNativeProofAxioms ``replayOne
  checkNativeProofAxioms ``savedValue
  checkNativeProofAxioms ``rollbackInsert
  checkNativeProofAxioms ``rollbackDelete
  checkNativeProofAxioms ``depthSpec
  checkNativeProofAxioms ``depthVariant
  checkNativeProofAxioms ``depthOverflow
  checkNativeProofAxioms ``depthResult
  checkNativeProofAxioms ``beforeLink
  checkNativeProofAxioms ``linkInvariant
  checkNativeProofAxioms ``unchangedView
  checkNativeProofAxioms ``linkedFields
  checkNativeProofAxioms ``nonempty
  checkNativeProofAxioms ``validAfterTake
  checkNativeProofAxioms ``validAfterPush
  checkNativeProofAxioms ``validStore

end
end NativeProof.StorePush
