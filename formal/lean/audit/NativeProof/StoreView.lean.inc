-- Appended after StoreOrigin.lean.inc by kvstore_decrease.py.

namespace NativeProof.StoreOrigin

open MakotoPkg MakotoPkg.m_kvstore MakotoPkg.m_collections
open Makoto.V2
noncomputable section

theorem viewBounded (s : StoreFields) : bounded (sf_view s) := by
  unfold sf_view sf_0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577
  exact entriesBounded _ _ _

def history (u : Option Node) : Prop :=
  ∀ n, u = some n → wf_07b6669656c647323556e646f4e6f64657d n ∧
    match n.f_rest with
    | some r => r.f_depth < n.f_depth
    | none => True

theorem inDomain (m : Table) (u : Option Node) (base : bounded m) (ok : history u) :
    admitted m u := by
  refine ⟨base, ?_⟩
  intro n h
  obtain ⟨wf, order⟩ := ok n h
  refine ⟨?_, order⟩
  obtain ⟨k, v, _ | child, d⟩ := n
  · rw [wf_07b6669656c647323556e646f4e6f64657d] at wf
    exact ⟨wf.1, wf.2.1, by simp, wf.2.2⟩
  · rw [wf_07b6669656c647323556e646f4e6f64657d] at wf
    exact ⟨wf.1, wf.2.1, by simpa using wf.2.2.1, wf.2.2.2⟩

theorem validTail (m : Table) (n : Node) (valid : admitted m (some n)) :
    admitted (sf_restore m (key n) n.f_prev) n.f_rest := by
  have node := (valid.2 n rfl).1
  apply inDomain _ _ _ node.2.2.1
  cases h : n.f_prev with
  | none => exact removeBounded m (key n) valid.1
  | some v =>
    exact insertBounded m (key n) v.elems valid.1 node.1.2.2 (node.2.1 v h).2.2

-- Each step uses the old key and saved value, with no off-domain fallback.
inductive Unwinds : Table → Option Node → Table → Prop where
  | done (m : Table) : Unwinds m none m
  | next (m : Table) (n : Node) (result : Table)
      (tail : Unwinds (sf_restore m (key n) n.f_prev) n.f_rest result) :
      Unwinds m (some n) result

theorem unwind (m : Table) (u : Option Node) (valid : admitted m u) :
    Unwinds m u (sf_replay m u) ∧ bounded (sf_replay m u) := by
  cases link : u with
  | none =>
    rw [link] at valid
    rw [sf_replay]
    unfold admitted at valid
    rw [dif_pos valid]
    exact ⟨.done _, valid.1⟩
  | some n =>
    rw [link] at valid
    rw [step _ _ valid]
    obtain ⟨tail, ranges⟩ := unwind _ _ (validTail m n valid)
    exact ⟨.next m n _ tail, ranges⟩
termination_by (sf_depth_of u + 1).toNat
decreasing_by exact Makoto.Termination.embedLast (replayEdge m u valid n link)

theorem originBounded (s : StoreFields) (ok : history s.f_undo) :
    Unwinds (sf_view s) s.f_undo (sf_origin s) ∧ bounded (sf_origin s) :=
  unwind _ _ (inDomain _ _ (viewBounded s) ok)

-- Use the exact, unreduced Ukehi statements as the types of these four proofs.
theorem viewRefinement : @view@ := by
  intro s _
  exact viewBounded s

theorem restoreRefinement : @restore@ := by
  intro m k prev base bk saved
  cases prev with
  | none => exact removeBounded m k base
  | some v => exact insertBounded m k v.elems base bk (saved v rfl).2.2

theorem replayRefinement : @replay@ := by
  intro m u base ok
  cases u with
  | none => exact base
  | some n => exact (unwind _ _ (validTail m n ⟨base, ok⟩)).2

theorem originRefinement : @origin@ := by
  intro s ok
  exact (unwind (sf_view s) s.f_undo ⟨viewBounded s, ok.1.2⟩).2

run_cmd do
  checkNativeProofAxioms ``validTail
  checkNativeProofAxioms ``originBounded
  checkNativeProofAxioms ``viewRefinement
  checkNativeProofAxioms ``restoreRefinement
  checkNativeProofAxioms ``replayRefinement
  checkNativeProofAxioms ``originRefinement

end
end NativeProof.StoreOrigin
