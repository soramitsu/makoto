-- Bounds on byte maps and the table fold use only the collection declarations.
-- Both the standalone and linked proofs depend on these same lemmas.
namespace NativeProof.StoreOrigin

open MakotoPkg MakotoPkg.m_collections Makoto.V2
noncomputable section

abbrev Table := List Int → Option (List Int)

def bytes (v : List Int) : Prop :=
  ∀ i : Int, 0 ≤ i → i < Makoto.Seq.len v →
    0 ≤ Makoto.Seq.get v i ∧ Makoto.Seq.get v i ≤ 255

def bounded (m : Table) : Prop :=
  Set.finite (Map.dom m) ∧ ∀ k v, Map.get m k = some v → bytes k ∧ bytes v

theorem emptyBounded : bounded Map.empty := by
  refine ⟨⟨[], ?_⟩, ?_⟩
  · simp [Map.dom, Map.contains, Map.empty]
  · simp [Map.get, Map.empty]

theorem insertBounded (m : Table) (k v : List Int) (base : bounded m)
    (bk : bytes k) (bv : bytes v) : bounded (Map.insert m k v) := by
  obtain ⟨⟨xs, dom⟩, ranges⟩ := base
  refine ⟨⟨k :: xs, ?_⟩, ?_⟩
  · intro j
    by_cases h : j = k
    · simp [Map.dom, Map.contains, Map.insert, h]
    · simpa [Map.dom, Map.contains, Map.insert, h] using dom j
  · intro j w found
    by_cases h : j = k
    · subst j
      simp [Map.get, Map.insert] at found
      exact ⟨bk, found ▸ bv⟩
    · exact ranges j w (by simpa [Map.get, Map.insert, h] using found)

theorem removeBounded (m : Table) (k : List Int) (base : bounded m) :
    bounded (Map.remove m k) := by
  obtain ⟨⟨xs, dom⟩, ranges⟩ := base
  refine ⟨⟨xs.filter (fun j => j != k), ?_⟩, ?_⟩
  · intro j
    by_cases h : j = k
    · simp [Map.dom, Map.contains, Map.remove, h]
    · simpa [Map.dom, Map.contains, Map.remove, h] using dom j
  · intro j w found
    by_cases h : j = k
    · simp [Map.get, Map.remove, h] at found
    · exact ranges j w (by simpa [Map.get, Map.remove, h] using found)

-- Include every branch, including the default outside the declared domain.
theorem entriesBounded
    (es : Vec m_prelude.T_028737472696e673a3a537472696e672c5665633c75383e29)
    (count : Int) (base : Table) : bounded (sf_include_entries es count base) := by
  rw [sf_include_entries]
  split
  · rename_i valid
    split
    · exact valid.1.2
    · have limits := valid.2
      have elt := valid.1.1.2.2 (count - 1) (by omega) (by omega)
      exact insertBounded _ _ _ (entriesBounded es (count - 1) base) elt.1.2.2 elt.2.2.2
  · exact emptyBounded
termination_by (count + 1).toNat
decreasing_by omega

run_cmd do
  checkNativeProofAxioms ``entriesBounded

end
end NativeProof.StoreOrigin
