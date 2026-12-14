-- All definition obligations in the collection library. The prefix
-- refinement below uses only the domain for the reached recursive calls.
namespace NativeProof.CollectionDefinitions
open MakotoPkg MakotoPkg.m_collections Makoto.Seq Makoto.V2

private abbrev Entry := m_prelude.T_028737472696e673a3a537472696e672c5665633c75383e29
private abbrev Buckets := T_0486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e
private def vecShape (v : Vec Int) : Prop :=
  len v.elems ≤ cap v ∧ cap v ≤ 18446744073709551615 ∧
    ∀ i : Int, 0 ≤ i → i < len v.elems → 0 ≤ get v.elems i ∧ get v.elems i ≤ 255
private def chainShape (v : Vec Entry) : Prop :=
  len v.elems ≤ cap v ∧ cap v ≤ 18446744073709551615 ∧
    ∀ i : Int, 0 ≤ i → i < len v.elems →
      vecShape (get v.elems i).f_0.f_storage ∧ vecShape (get v.elems i).f_1
private def tableShape (t : Buckets) : Prop :=
  len t.f_buckets = 4 ∧ ∀ i : Int, 0 ≤ i → i < 4 → chainShape (get t.f_buckets i)

private def mapShape (m : List Int → Option (List Int)) : Prop :=
  Set.finite (Map.dom m) ∧ ∀ k v, Map.get m k = some v →
    (∀ i : Int, 0 ≤ i → i < len k → 0 ≤ get k i ∧ get k i ≤ 255) ∧
    (∀ i : Int, 0 ≤ i → i < len v → 0 ≤ get v i ∧ get v i ≤ 255)

-- Keep a finite list of keys. On a hit use the new entry's byte ranges,
-- on a miss use the ranges of the shorter prefix.
private theorem foldShape (es : Vec Entry) (n : Int) (m : List Int → Option (List Int))
    (shape : chainShape es) (base : mapShape m) (range : 0 ≤ n ∧ n ≤ len es.elems) :
    mapShape (sf_include_entries es n m) := by
  rw [sf_include_entries, dif_pos ⟨⟨shape, base⟩, range⟩]
  split
  · exact base
  · let e := get es.elems (n - 1)
    let k := m_string.sf_0737472696e673a3a537472696e673a3a76696577 e.f_0
    have elt := shape.2.2 (n - 1) (by omega) (by omega)
    obtain ⟨⟨keys, dom⟩, reads⟩ := foldShape es (n - 1) m shape base (by omega)
    refine ⟨⟨k :: keys, ?_⟩, ?_⟩
    · intro j
      by_cases same : j = k
      · subst j
        simp [k, e, Map.dom, Map.contains, Map.insert]
      · dsimp only [k, e] at same ⊢
        simpa [Map.dom, Map.contains, Map.insert, same] using dom j
    · intro j v found
      by_cases same : j = k
      · subst j
        simp [Map.get, Map.insert, k, e] at found
        exact ⟨elt.1.2.2, found ▸ elt.2.2.2⟩
      · dsimp only [k, e] at same
        exact reads j v (by simpa [Map.get, Map.insert, same] using found)
termination_by n.toNat
decreasing_by omega

theorem foldDomain : @collections::include_entries#d.spec_wf.1@ := by
  intros
  omega

theorem keyIndex : @collections::include_entries#d.spec_wf.2@ := by
  intros
  omega

theorem valueIndex : @collections::include_entries#d.spec_wf.3@ := by
  intros
  omega

theorem foldDomainDecrease : @collections::include_entries#d.termination.1@ := by
  intros
  omega

theorem foldRange : @collections::include_entries#d.refinement.1@ := by
  intro es n m shape base range
  have result := foldShape es n m shape base range
  rw [sf_include_entries, dif_pos ⟨⟨shape, base⟩, range⟩] at result
  by_cases zero : n = 0
  · rw [if_pos zero]
    exact base
  · rw [if_neg zero]
    rw [dif_neg zero] at result
    exact result

run_cmd do
  checkNativeProofAxioms ``foldDomain
  checkNativeProofAxioms ``keyIndex
  checkNativeProofAxioms ``valueIndex
  checkNativeProofAxioms ``foldDomainDecrease
  checkNativeProofAxioms ``foldRange

theorem hashDomain : @collections::hash_prefix#d.spec_wf.1@ := by
  intros
  omega

theorem hashIndex : @collections::hash_prefix#d.spec_wf.2@ := by
  intros
  omega

theorem modulus : @collections::hash_prefix#d.spec_wf.3@ := by
  intros
  decide

theorem hashDomainDecrease : @collections::hash_prefix#d.termination.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``hashDomain
  checkNativeProofAxioms ``hashIndex
  checkNativeProofAxioms ``modulus
  checkNativeProofAxioms ``hashDomainDecrease

theorem lastIndex : @collections::chain_valid#d.spec_wf.1@ := by
  intros
  omega

theorem keyLength : @collections::chain_valid#d.spec_wf.2@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem shorterChain : @collections::chain_valid#d.spec_wf.3@ := by
  intros
  omega

theorem shorterFold : @collections::chain_valid#d.spec_wf.4@ := by
  intros
  omega

theorem lastIndexDecrease : @collections::chain_valid#d.termination.1@ := by
  intros
  omega

run_cmd do
  checkNativeProofAxioms ``lastIndex
  checkNativeProofAxioms ``keyLength
  checkNativeProofAxioms ``shorterChain
  checkNativeProofAxioms ``shorterFold
  checkNativeProofAxioms ``lastIndexDecrease

theorem bucket0 : @collections::valid#d.spec_wf.1@ := by
  intro _ shape
  intros
  rw [shape.1]
  decide

theorem length0 : @collections::valid#d.spec_wf.2@ := by
  exact bucket0

theorem count0 : @collections::valid#d.spec_wf.3@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem bucket1 : @collections::valid#d.spec_wf.4@ := by
  intro _ shape
  intros
  rw [shape.1]
  decide

theorem length1 : @collections::valid#d.spec_wf.5@ := by
  exact bucket1

theorem count1 : @collections::valid#d.spec_wf.6@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem bucket2 : @collections::valid#d.spec_wf.7@ := by
  intro _ shape
  intros
  rw [shape.1]
  decide

theorem length2 : @collections::valid#d.spec_wf.8@ := by
  exact bucket2

theorem count2 : @collections::valid#d.spec_wf.9@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem bucket3 : @collections::valid#d.spec_wf.10@ := by
  intro _ shape
  intros
  rw [shape.1]
  decide

theorem length3 : @collections::valid#d.spec_wf.11@ := by
  exact bucket3

theorem count3 : @collections::valid#d.spec_wf.12@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

run_cmd do
  checkNativeProofAxioms ``bucket0
  checkNativeProofAxioms ``length0
  checkNativeProofAxioms ``count0
  checkNativeProofAxioms ``bucket1
  checkNativeProofAxioms ``length1
  checkNativeProofAxioms ``count1
  checkNativeProofAxioms ``bucket2
  checkNativeProofAxioms ``length2
  checkNativeProofAxioms ``count2
  checkNativeProofAxioms ``bucket3
  checkNativeProofAxioms ``length3
  checkNativeProofAxioms ``count3

private theorem four (a b c d : Vec Entry)
    (ha : chainShape a) (hb : chainShape b) (hc : chainShape c) (hd : chainShape d) :
    tableShape ⟨[a, b, c, d]⟩ := by
  refine ⟨rfl, ?_⟩
  intro i lo hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd

private theorem blank : chainShape ⟨[], 0⟩ := by
  refine ⟨by decide, by decide, ?_⟩
  intro i lo hi
  change i < 0 at hi
  omega

theorem emptyShape : @collections::empty_table#d.refinement.1@ := by
  exact four _ _ _ _ blank blank blank blank

theorem singletonHash : @collections::singleton_table#d.spec_wf.1@ := by
  intros
  exact ⟨len_nonneg _, Int.le_refl _⟩

theorem singletonShape : @collections::singleton_table#d.refinement.1@ := by
  intro key value ks vs
  have one : chainShape ⟨[⟨key, value⟩], 1⟩ := by
    refine ⟨show (1 : Int) ≤ 1 by decide, show (1 : Int) ≤ 18446744073709551615 by decide, ?_⟩
    intro i lo hi
    change i < 1 at hi
    rw [show i = 0 by omega]
    exact ⟨ks, vs⟩
  split
  · exact four _ _ _ _ one blank blank blank
  · split
    · exact four _ _ _ _ blank one blank blank
    · split
      · exact four _ _ _ _ blank blank one blank
      · exact four _ _ _ _ blank blank blank one

run_cmd do
  checkNativeProofAxioms ``emptyShape
  checkNativeProofAxioms ``singletonHash
  checkNativeProofAxioms ``singletonShape

end NativeProof.CollectionDefinitions
