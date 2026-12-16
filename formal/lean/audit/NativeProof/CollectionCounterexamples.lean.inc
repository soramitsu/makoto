-- These four-bucket tables have byte-sized entries in bounded vectors.
-- Each table violates just one of the placement and uniqueness conditions.
namespace NativeProof.CollectionCounterexamples
open MakotoPkg MakotoPkg.m_collections Makoto.Seq Makoto.V2
noncomputable section

private abbrev Entry := m_prelude.T_028737472696e673a3a537472696e672c5665633c75383e29
private abbrev Table := T_0486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e
private abbrev view := sf_0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577
private abbrev key := m_string.sf_0737472696e673a3a537472696e673a3a76696577
private def entry (k v : Int) : Entry := ⟨m_string.sf_from_bytes ⟨[k], 1⟩, ⟨[v], 1⟩⟩
private def blank : Vec Entry := ⟨[], 0⟩
private def single (k : Int) : Vec Entry := ⟨[entry k 2], 1⟩
private def twice : Vec Entry := ⟨[entry 67 1, entry 67 2], 2⟩
private def table (v : Vec Entry) : Table := ⟨[blank, blank, blank, v]⟩

private def bytes (v : Vec Int) : Prop :=
  len v.elems ≤ cap v ∧ cap v ≤ 18446744073709551615 ∧
    ∀ i, 0 ≤ i → i < len v.elems → 0 ≤ get v.elems i ∧ get v.elems i ≤ 255
private def shape (v : Vec Entry) : Prop :=
  len v.elems ≤ cap v ∧ cap v ≤ 18446744073709551615 ∧
    ∀ i, 0 ≤ i → i < len v.elems →
      bytes (get v.elems i).f_0.f_storage ∧ bytes (get v.elems i).f_1

private theorem byte (n : Int) (h : 0 ≤ n ∧ n ≤ 255) : bytes ⟨[n], 1⟩ := by
  refine ⟨Int.le_refl 1, show (1 : Int) ≤ 18446744073709551615 by decide, ?_⟩
  intro i lo hi
  change i < 1 at hi
  rw [show i = 0 by omega]
  exact h

private theorem singleOK (k : Int) (h : 0 ≤ k ∧ k ≤ 255) : shape (single k) := by
  refine ⟨Int.le_refl 1, show (1 : Int) ≤ 18446744073709551615 by decide, ?_⟩
  intro i lo hi
  change i < 1 at hi
  rw [show i = 0 by omega]
  exact ⟨byte k h, byte 2 (by decide)⟩

private theorem twiceOK : shape twice := by
  refine ⟨by decide, by decide, ?_⟩
  intro i lo hi
  change i < 2 at hi
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · exact ⟨byte 67 (by decide), byte 1 (by decide)⟩
  · exact ⟨byte 67 (by decide), byte 2 (by decide)⟩

private theorem bucket (k : Int) (h : 0 ≤ k ∧ k ≤ 255) : sf_hash_prefix [k] 1 = k % 4 := by
  have bs := (byte k h).2.2
  rw [sf_hash_prefix, dif_pos ⟨bs, by decide, Int.le_refl 1⟩, dif_neg (by decide : (1 : Int) ≠ 0),
    sf_hash_prefix, dif_pos ⟨bs, by decide, show (1 : Int) - 1 ≤ 1 by decide⟩, dif_pos (by decide : (1 : Int) - 1 = 0)]
  change ((0 : Int) * 3 + k) % 4 = k % 4
  simp

private theorem emptyOK :
    Set.finite (Map.dom (@Map.empty (List Int) (List Int))) ∧
    ∀ k v, Map.get (@Map.empty (List Int) (List Int)) k = some v →
      (∀ i, 0 ≤ i → i < len k → 0 ≤ get k i ∧ get k i ≤ 255) ∧
      (∀ i, 0 ≤ i → i < len v → 0 ≤ get v i ∧ get v i ≤ 255) := by
  refine ⟨⟨[], ?_⟩, ?_⟩
  · simp [Map.dom, Map.contains, Map.empty]
  · simp [Map.get, Map.empty]

private theorem emptyFold : sf_include_entries blank 0 Map.empty = Map.empty := by
  have ok : shape blank := by
    refine ⟨by decide, by decide, ?_⟩
    intro i lo hi
    change i < 0 at hi
    omega
  rw [sf_include_entries, dif_pos ⟨⟨ok, emptyOK⟩, by decide, by decide⟩, dif_pos rfl]

private theorem lastRead (v : Vec Entry) (n : Int) (ok : shape v) (pos : 0 < n)
    (hi : n ≤ len v.elems) :
    sf_include_entries v n Map.empty (key (get v.elems (n - 1)).f_0) =
      some (get v.elems (n - 1)).f_1.elems := by
  rw [sf_include_entries, dif_pos ⟨⟨ok, emptyOK⟩, Int.le_of_lt pos, hi⟩,
    dif_neg (Int.ne_of_gt pos)]
  simp [Map.insert, key]

private theorem tableFold (v : Vec Entry) :
    view (table v) = sf_include_entries v (len v.elems) Map.empty := by
  change sf_include_entries v (len v.elems) (sf_include_entries blank 0
    (sf_include_entries blank 0 (sf_include_entries blank 0 Map.empty))) = _
  rw [emptyFold, emptyFold, emptyFold]

-- Read both conditions in the production predicate at the final entry.
private theorem validLast (v : Vec Entry) (n : Int) (ok : shape v) (pos : 0 < n)
    (hi : n ≤ len v.elems) (valid : sf_chain_valid v n 3) :
    let k := key (get v.elems (n - 1)).f_0
    sf_hash_prefix k (len k) = 3 ∧
      ¬ Set.contains (Map.dom (sf_include_entries v (n - 1) Map.empty)) k = true := by
  rw [sf_chain_valid, dif_pos ⟨ok, Int.le_of_lt pos, hi⟩, dif_neg (Int.ne_of_gt pos)] at valid
  dsimp only at valid
  split at valid
  · rename_i placed
    split at valid
    · exact ⟨placed, by assumption⟩
    · contradiction
  · contradiction

-- A hashes to bucket 1. A miss there cannot rule out a misplaced entry in bucket 3.
theorem misplacedMiss :
    sf_hash_prefix [65] 1 = 1 ∧
    (¬ sf_valid (table (single 65))) ∧
    sf_include_entries (get (table (single 65)).f_buckets 1)
      (len (get (table (single 65)).f_buckets 1).elems) Map.empty [65] = none ∧
    view (table (single 65)) [65] = some [2] := by
  refine ⟨bucket 65 (by decide), ?_, ?_, ?_⟩
  · intro valid
    have wrong : sf_hash_prefix [65] 1 = 3 :=
      (validLast _ 1 (singleOK 65 (by decide)) (by decide) (by decide) valid.2).1
    rw [bucket 65 (by decide)] at wrong
    contradiction
  · exact congrFun emptyFold [65]
  · rw [tableFold]
    exact lastRead _ 1 (singleOK 65 (by decide)) (by decide) (by decide)

-- Both copies of C hash to bucket 3. The first matching entry carries 1,
-- while the fold records the later value 2.
theorem firstMatchShadowed :
    sf_hash_prefix [67] 1 = 3 ∧ key (get twice.elems 0).f_0 = [67] ∧
    key (get twice.elems 1).f_0 = [67] ∧ (¬ sf_valid (table twice)) ∧
    view (table twice) [67] ≠ some (get twice.elems 0).f_1.elems := by
  refine ⟨bucket 67 (by decide), rfl, rfl, ?_, ?_⟩
  · intro valid
    apply (validLast twice 2 twiceOK (by decide) (by decide) valid.2).2
    have first : sf_include_entries twice 1 Map.empty [67] = some [1] :=
      lastRead twice 1 twiceOK (by decide) (by decide)
    change (sf_include_entries twice 1 Map.empty [67]).isSome = true
    rw [first]
    rfl
  have hit : sf_include_entries twice (len twice.elems) Map.empty [67] = some [2] :=
    lastRead twice 2 twiceOK (by decide) (by decide)
  rw [tableFold, hit]
  decide

-- The actual splice at index zero leaves a second copy. A map deletion removes the key.
theorem removalLeavesCopy :
    (single 67).elems = concat (subrange twice.elems 0 0) (subrange twice.elems 1 (len twice.elems)) ∧
    view (table (single 67)) ≠ Map.remove (view (table twice)) [67] := by
  refine ⟨rfl, ?_⟩
  intro same
  have hit : view (table (single 67)) [67] = some [2] := by
    rw [tableFold]
    exact lastRead _ 1 (singleOK 67 (by decide)) (by decide) (by decide)
  rw [same] at hit
  simp [Map.remove] at hit

run_cmd do
  checkNativeProofAxioms ``misplacedMiss
  checkNativeProofAxioms ``firstMatchShadowed
  checkNativeProofAxioms ``removalLeavesCopy

end
end NativeProof.CollectionCounterexamples
