-- Appended to the regenerated declarations and the store range proofs.
-- Each theorem marked by a placeholder uses its complete emitted goal.
namespace NativeProof.StoreOrigin
open MakotoPkg MakotoPkg.m_collections Makoto.V2
noncomputable section

abbrev Chain := Vec m_prelude.T_028737472696e673a3a537472696e672c5665633c75383e29
abbrev atKey (es : Chain) (i : Int) :=
  m_string.sf_0737472696e673a3a537472696e673a3a76696577 (Makoto.Seq.get es.elems i).f_0
abbrev atValue (es : Chain) (i : Int) :=
  (Makoto.Seq.get es.elems i).f_1.elems

-- Project both the positive and the negative lookup facts of a chain.
-- The domain of include_entries depends on its base, even when n = 0.
theorem foldValid (es : Chain) (n b : Int) (base : Table) (bound : bounded base)
    (valid : sf_chain_valid es n b) :
    sf_include_entries es n base =
      (if n = 0 then base else Map.insert (sf_include_entries es (n-1) base)
        (atKey es (n-1)) (atValue es (n-1))) := by
  rw [sf_chain_valid] at valid
  split at valid
  · rename_i domain
    rw [sf_include_entries, dif_pos ⟨⟨domain.1, bound⟩, domain.2⟩]
    by_cases h : n = 0
    · rw [dif_pos h, if_pos h]
    · rw [dif_neg h, if_neg h]
  · contradiction

theorem chainStep (es : Chain) (n b : Int) (valid : sf_chain_valid es n b)
    (nz : n ≠ 0) :
    0 < n ∧ sf_chain_valid es (n-1) b ∧
    sf_hash_prefix (atKey es (n-1)) (Makoto.Seq.len (atKey es (n-1))) = b ∧
    sf_include_entries es (n-1) Map.empty (atKey es (n-1)) = none := by
  rw [sf_chain_valid] at valid
  split at valid
  · rename_i domain
    have hn := domain.2.1
    dsimp only at valid
    split at valid
    · rename_i hash
      split at valid
      · rename_i test
        refine ⟨by omega, valid, hash, ?_⟩
        simpa [Set.contains, Map.dom, Map.contains, atKey] using test
      · contradiction
    · contradiction
  · contradiction

theorem otherBucket (es : Chain) (n b : Int) (k : List Int) (base : Table)
    (bound : bounded base) (valid : sf_chain_valid es n b)
    (other : sf_hash_prefix k (Makoto.Seq.len k) ≠ b) :
    sf_include_entries es n base k = base k := by
  rw [foldValid _ _ _ base bound valid]
  split
  · rfl
  · rename_i nz
    obtain ⟨pos, prior, hash, _⟩ := chainStep es n b valid nz
    have diff : k ≠ atKey es (n-1) := by
      intro e
      apply other
      rw [e]
      exact hash
    rw [Map.insert, if_neg diff]
    exact otherBucket es (n-1) b k base bound prior other
termination_by n.toNat
decreasing_by omega

theorem emptyAt (es : Chain) (n b : Int) (k : List Int) (base : Table)
    (bound : bounded base) (valid : sf_chain_valid es n b) (h : base k = none) :
    sf_include_entries es n base k = sf_include_entries es n Map.empty k := by
  rw [foldValid _ _ _ base bound valid, foldValid _ _ _ _ emptyBounded valid]
  by_cases zero : n = 0
  · rw [if_pos zero, if_pos zero]
    exact h
  · obtain ⟨pos, prior, _, _⟩ := chainStep es n b valid zero
    rw [if_neg zero, if_neg zero, Map.insert, Map.insert]
    by_cases same : k = atKey es (n-1)
    · rw [if_pos same, if_pos same]
    · rw [if_neg same, if_neg same]
      exact emptyAt es (n-1) b k base bound prior h
termination_by n.toNat
decreasing_by omega

-- The uniqueness premise of chain_valid rules out a later overwrite.
theorem foundInChain (es : Chain) (n b i : Int)
    (valid : sf_chain_valid es n b) (lo : 0 ≤ i) (hi : i < n) :
    sf_include_entries es n Map.empty (atKey es i) = some (atValue es i) := by
  have nz : n ≠ 0 := by omega
  obtain ⟨pos, prior, _, absent⟩ := chainStep es n b valid nz
  rw [foldValid _ _ _ _ emptyBounded valid, if_neg nz, Map.insert]
  by_cases last : i = n-1
  · rw [last, if_pos rfl]
  · have earlier := foundInChain es (n-1) b i prior lo (by omega)
    have diff : atKey es i ≠ atKey es (n-1) := by
      intro eq
      rw [eq, absent] at earlier
      contradiction
    rw [if_neg diff]
    exact earlier
termination_by n.toNat
decreasing_by omega
-- The four folds occur in the emitted view from bucket 0 through bucket 3.
-- Buckets before the chosen one leave this lookup empty. Those after it
-- preserve the selected value, including the case where that value is none.
theorem selectedBucket (t : T_0486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e)
    (k : List Int) (b : Int) (range : 0 ≤ b ∧ b < 4)
    (hash : b = sf_hash_prefix k (Makoto.Seq.len k)) (valid : sf_valid t) :
    sf_0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577 t k =
      sf_include_entries (Makoto.Seq.get t.f_buckets b)
        (Makoto.Seq.len (Makoto.Seq.get t.f_buckets b).elems) Map.empty k := by
  let bucket (i : Int) := Makoto.Seq.get t.f_buckets i
  let add (i : Int) (m : Table) := sf_include_entries (bucket i) (Makoto.Seq.len (bucket i).elems) m
  let m0 := add 0 Map.empty
  let m1 := add 1 m0
  let m2 := add 2 m1
  change add 3 m2 k = add b Map.empty k
  obtain ⟨⟨⟨v0, v1⟩, v2⟩, v3⟩ := valid
  have ok0 : bounded m0 := entriesBounded _ _ _
  have ok1 : bounded m1 := entriesBounded _ _ _
  have ok2 : bounded m2 := entriesBounded _ _ _
  have skip0 (h : b ≠ 0) : m0 k = none :=
    otherBucket _ _ _ k _ emptyBounded v0 (hash ▸ h)
  have skip1 (h : b ≠ 1) : m1 k = m0 k :=
    otherBucket _ _ _ k _ ok0 v1 (hash ▸ h)
  have skip2 (h : b ≠ 2) : m2 k = m1 k :=
    otherBucket _ _ _ k _ ok1 v2 (hash ▸ h)
  have skip3 (h : b ≠ 3) : add 3 m2 k = m2 k :=
    otherBucket _ _ _ k _ ok2 v3 (hash ▸ h)
  have choice : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases choice with rfl | rfl | rfl | rfl
  · rw [skip3 (by decide), skip2 (by decide), skip1 (by decide)]
  · rw [skip3 (by decide), skip2 (by decide)]
    exact emptyAt _ _ _ k _ ok0 v1 (skip0 (by decide))
  · rw [skip3 (by decide)]
    exact emptyAt _ _ _ k _ ok1 v2 ((skip1 (by decide)).trans (skip0 (by decide)))
  · exact emptyAt _ _ _ k _ ok2 v3
      ((skip2 (by decide)).trans ((skip1 (by decide)).trans (skip0 (by decide))))

theorem validBucket (t : T_0486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e)
    (b : Int) (range : 0 ≤ b ∧ b < 4) (valid : sf_valid t) :
    sf_chain_valid (Makoto.Seq.get t.f_buckets b)
      (Makoto.Seq.len (Makoto.Seq.get t.f_buckets b).elems) b := by
  obtain ⟨⟨⟨v0, v1⟩, v2⟩, v3⟩ := valid
  have choice : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases choice with rfl | rfl | rfl | rfl <;> assumption

-- Derive both search lemmas without using the per-bucket conclusions
-- supplied by the proof calls in their bodies.
theorem tableHit : @collections::table_hit#d.lemma.1@ := by
  intro t q b i _ _ _ _ _ valid hash found
  intros
  have view := selectedBucket t q b hash.1 hash.2.symm valid
  have hit := foundInChain _ _ _ i (validBucket t b hash.1 valid) found.1.1 found.1.2
  have same : atKey (Makoto.Seq.get t.f_buckets b) i = q := found.2
  rw [same] at hit
  exact view.trans hit

theorem tableMiss : @collections::table_miss#d.lemma.1@ := by
  intro t q b _ _ _ _ _ valid hash absent
  intros
  have view := selectedBucket t q b hash.1 hash.2.symm valid
  unfold Set.contains Map.dom Map.contains
  rw [view]
  exact absent

theorem allocationError : @collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s18.postcondition.1@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ err result
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ returned _
  rw [returned]
  exact ⟨fun impossible => ((by decide : (1 : Int) ≠ 0) impossible).elim,
    fun _ => ⟨fun _ => trivial, fun neg => neg rfl⟩⟩

-- The successful return site includes both a miss and a copied value.
theorem lookupResult : @collections::collections::HashMap<string::String,Vec<u8>>::try_get_clone#s29.postcondition.1@ := by
  intro t key hash t0 b j search opt i empty t4 first t5 t6 size room reserved copy
    t8 t9 t10 j' i' extended last payload ok found nothing missing miss result
  intro _ _ valid _ h5 h6 h7 _ h9 h10 _ _ h13 h14 branches h16 h17 _ _ h20 _ h22 h23 _
    _ _ _ _ _ _ _ _ _ h34 _ _ h37 _ _ _ _ h42 _ _ h45 _ _ _ h49 _ h51
    h52 _ h54 _ h56 _ _ h59 _ h61 _ bindMiss _ h65 h66
  -- h13 is the contract of find. We do not use the lookup facts added by
  -- the two calls to table_hit and table_miss (h18 and h58).
  let k := m_string.sf_0737472696e673a3a537472696e673a3a76696577 key
  have index : j = hash := by rw [h9, h7, h6]
  have range : 0 ≤ j ∧ j < 4 := ⟨h10.1, by rw [index]; exact h5.1⟩
  have bucket := selectedBucket t k j range (index.trans h5.2) valid
  rcases branches with yes | no
  · have link : search = some i := h14.symm.trans (h16 yes)
    clear h14
    subst search
    dsimp only at h13
    have hit := foundInChain _ _ _ i (validBucket t j range valid) (h17 yes).1 h13.1
    have same : atKey (Makoto.Seq.get t.f_buckets j) i = k := h13.2
    rw [same] at hit
    rw [h65 yes, h56 yes, h54 yes, h52 yes]
    refine ⟨fun _ => ?_, fun neg => (neg rfl).elim⟩
    change sf_0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577 t k = some last.elems
    -- Trace the actual slice copy back through reservation to the empty vector.
    rw [h51 yes, h49 yes, h37 yes, h34 yes, h23 yes, h22 yes, h20 yes, h42 yes, h45 yes, ← h9]
    exact bucket.trans hit
  · have absent : opt = none := by
      cases value : opt with
      | none => rfl
      | some x =>
        rw [value] at no
        contradiction
    subst search
    subst opt
    rw [h66 no, bindMiss no, h61 no, h59 no]
    refine ⟨fun _ => ?_, fun neg => (neg rfl).elim⟩
    change ¬ (sf_0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577 t k).isSome = true
    rw [bucket]
    exact h13

run_cmd do
  checkNativeProofAxioms ``foldValid
  checkNativeProofAxioms ``chainStep
  checkNativeProofAxioms ``otherBucket
  checkNativeProofAxioms ``emptyAt
  checkNativeProofAxioms ``foundInChain
  checkNativeProofAxioms ``selectedBucket
  checkNativeProofAxioms ``validBucket
  checkNativeProofAxioms ``tableHit
  checkNativeProofAxioms ``tableMiss
  checkNativeProofAxioms ``allocationError
  checkNativeProofAxioms ``lookupResult

end
end NativeProof.StoreOrigin
