-- Appended to the exact declarations checked by kvstore_decrease.py.
-- The comparison is extensional, including the case of an absent old key.
namespace NativeProof.StoreOrigin

open MakotoPkg MakotoPkg.m_kvstore
noncomputable section

abbrev StoreFields := T_07b6669656c64732353746f72657d
abbrev Table := List Int → Option (List Int)
abbrev Node := T_07b6669656c647323556e646f4e6f64657d
abbrev key (n : Node) := m_string.sf_0737472696e673a3a537472696e673a3a76696577 n.f_key

theorem restore (prior current : Table) (k : List Int) (prev : Option (Makoto.V2.Vec Int))
    (saved : prev.map Makoto.V2.Vec.elems = prior k)
    (other : ∀ j, j ≠ k → current j = prior j) :
    sf_restore current k prev = prior := by
  funext j
  by_cases h : j = k
  · subst j
    rw [← saved]
    cases prev <;> simp [sf_restore, Makoto.V2.Map.insert, Makoto.V2.Map.remove]
  · cases prev <;> simp [sf_restore, Makoto.V2.Map.insert, Makoto.V2.Map.remove, h, other j h]

theorem step (m : Table) (n : Node) (valid : admitted m (some n)) :
    sf_replay m (some n) = sf_replay (sf_restore m (key n) n.f_prev) n.f_rest := by
  rw [sf_replay]
  unfold admitted at valid
  rw [dif_pos valid]

-- Only the post-update table and the pushed node need to be in the replay domain.
-- Nothing here assumes the desired equality of origins.
theorem push (s t : StoreFields) (n : Node)
    (top : t.f_undo = some n) (tail : n.f_rest = s.f_undo)
    (saved : n.f_prev.map Makoto.V2.Vec.elems = sf_view s (key n))
    (other : ∀ j, j ≠ key n → sf_view t j = sf_view s j)
    (valid : admitted (sf_view t) t.f_undo) :
    sf_origin t = sf_origin s := by
  change sf_replay (sf_view t) t.f_undo = sf_replay (sf_view s) s.f_undo
  rw [top] at valid ⊢
  rw [step _ _ valid, restore _ _ _ _ saved other, tail]

theorem putOrDelete (s t : StoreFields) (n : Node)
    (top : t.f_undo = some n) (tail : n.f_rest = s.f_undo)
    (saved : n.f_prev.map Makoto.V2.Vec.elems = sf_view s (key n))
    (update : (∃ v, sf_view t = Makoto.V2.Map.insert (sf_view s) (key n) v) ∨
                    sf_view t = Makoto.V2.Map.remove (sf_view s) (key n))
    (valid : admitted (sf_view t) t.f_undo) :
    sf_origin t = sf_origin s := by
  apply push s t n top tail saved _ valid
  intro j h
  rcases update with ⟨v, eq⟩ | eq
  · simp [eq, Makoto.V2.Map.insert, h]
  · simp [eq, Makoto.V2.Map.remove, h]

theorem undo (s t : StoreFields) (n : Node)
    (top : s.f_undo = some n) (tail : t.f_undo = n.f_rest)
    (restored : sf_view t = sf_restore (sf_view s) (key n) n.f_prev)
    (valid : admitted (sf_view s) s.f_undo) :
    sf_origin t = sf_origin s := by
  change sf_replay (sf_view t) t.f_undo = sf_replay (sf_view s) s.f_undo
  rw [top] at valid ⊢
  rw [step _ _ valid, restored, tail]

-- At the changed key, an incorrect saved value can never restore the old map.
theorem wrongPrior (prior current : Table) (k : List Int) (prev : Option (Makoto.V2.Vec Int))
    (bad : prev.map Makoto.V2.Vec.elems ≠ prior k) : sf_restore current k prev ≠ prior := by
  intro eq
  apply bad
  rw [← eq]
  cases prev <;> simp [sf_restore, Makoto.V2.Map.insert, Makoto.V2.Map.remove]

theorem changedNeighbor (prior current : Table) (j k : List Int)
    (prev : Option (Makoto.V2.Vec Int)) (other : j ≠ k) (bad : current j ≠ prior j) :
    sf_restore current k prev ≠ prior := by
  intro eq
  apply bad
  rw [← eq]
  cases prev <;> simp [sf_restore, Makoto.V2.Map.insert, Makoto.V2.Map.remove, other]

run_cmd do
  checkNativeProofAxioms ``restore
  checkNativeProofAxioms ``step
  checkNativeProofAxioms ``push
  checkNativeProofAxioms ``putOrDelete
  checkNativeProofAxioms ``undo
  checkNativeProofAxioms ``wrongPrior
  checkNativeProofAxioms ``changedNeighbor
end
end NativeProof.StoreOrigin
