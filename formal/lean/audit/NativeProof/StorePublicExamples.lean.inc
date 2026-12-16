-- The store examples use the single-byte key "k". Its bucket differs
-- from the bucket in the public collection examples.
namespace NativeProof.StoreOrigin.PublicExamples
open MakotoPkg MakotoPkg.m_kvstore MakotoPkg.m_collections Makoto.V2
open NativeProof.StoreOrigin.CollectionExamples
noncomputable section

def singleton (n : Int) : Buckets :=
  sf_singleton_table (m_string.sf_from_bytes (lit 107)) (lit n)

def bareStore (m : Buckets) : StoreFields := ⟨m, none⟩

theorem keyOK : vecOK (lit 107) := byteOK _ (by decide) (by decide)
theorem keyAscii : m_string.sf_utf8 [107] := ascii _ (by decide) (by decide)

private def lastChain (n : Int) : Vec Entry :=
  ⟨[⟨m_string.sf_from_bytes (lit 107), lit n⟩], 1⟩

private theorem lastOK (n : Int) (ok : vecOK (lit n)) : chainOK (lastChain n) := by
  refine ⟨show (1 : Int) ≤ 1 by decide, show (1 : Int) ≤ 18446744073709551615 by decide, ?_⟩
  intro i lo hi
  change i < 1 at hi
  rw [show i = 0 by omega]
  exact ⟨keyOK, ok⟩

private theorem keyBucket : bucketOf [107] = 3 := by
  rw [hashOne _ (by decide) (by decide)]
  decide

private theorem keyPlacement (n : Int) :
    singleton n = ⟨[blank, blank, blank, lastChain n]⟩ := by
  unfold singleton sf_singleton_table
  have h := keyBucket
  change sf_hash_prefix (m_string.sf_0737472696e673a3a537472696e673a3a76696577
      (m_string.sf_from_bytes (lit 107))) (Makoto.Seq.len
        (m_string.sf_0737472696e673a3a537472696e673a3a76696577 (m_string.sf_from_bytes (lit 107)))) = 3 at h
  rw [h, if_neg (by decide : (3 : Int) ≠ 0), if_neg (by decide : (3 : Int) ≠ 1),
      if_neg (by decide : (3 : Int) ≠ 2)]
  rfl

theorem singletonOK (n : Int) (ok : vecOK (lit n)) : shapeOK (singleton n) := by
  rw [keyPlacement]
  refine ⟨rfl, ?_⟩
  intro i lo hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases idx with rfl | rfl | rfl | rfl
  · exact blankOK
  · exact blankOK
  · exact blankOK
  · exact lastOK n ok

theorem singletonValid (n : Int) (ok : vecOK (lit n)) : sf_valid (singleton n) := by
  rw [keyPlacement]
  have nil (b : Int) := (validLaw blank b blankOK).mpr (by simp [blank, placeOK])
  refine ⟨⟨⟨nil 0, nil 1⟩, nil 2⟩, (validLaw _ 3 (lastOK n ok)).mpr ?_⟩
  exact ⟨List.forall_mem_singleton.mpr keyBucket, by simp [lastChain]⟩

theorem singletonView (n : Int) (ok : vecOK (lit n)) :
    contents (singleton n) = Map.insert Map.empty [107] [n] := by
  rw [keyPlacement]
  have nil : sf_include_entries blank (Makoto.Seq.len blank.elems) Map.empty = Map.empty :=
    includeLaw _ _ blankOK emptyBounded
  change sf_include_entries (lastChain n) (Makoto.Seq.len (lastChain n).elems)
    (sf_include_entries blank (Makoto.Seq.len blank.elems)
      (sf_include_entries blank (Makoto.Seq.len blank.elems)
        (sf_include_entries blank (Makoto.Seq.len blank.elems) Map.empty))) = _
  rw [nil, nil, nil, includeLaw _ _ (lastOK n ok) emptyBounded]
  rfl

theorem bareOrigin (m : Buckets) : sf_origin (bareStore m) = contents m := by
  have valid := inDomain (contents m) none (viewBounded (bareStore m)) (by simp [history])
  unfold admitted at valid
  change sf_replay (contents m) none = contents m
  rw [sf_replay, dif_pos valid]

theorem bareEmptyOK : @kvstore::@example1#d.example.1@ := by
  refine ⟨⟨emptyOK, ?_⟩, emptyValid⟩
  intro _ eq
  contradiction

theorem bareSingleOK : @kvstore::@example2#d.example.1@ := by
  refine ⟨⟨singletonOK 1 firstOK, ?_⟩, singletonValid 1 firstOK⟩
  intro _ eq
  contradiction

theorem newValid : @kvstore::@example1#d.refinement.1@ := by
  intros
  exact emptyValid

theorem newResult : @kvstore::@example1#d.example.2@ := by
  refine ⟨emptyValid, ⟨emptyView, ?_⟩, rfl⟩
  exact (bareOrigin sf_empty_table).trans emptyView

theorem wrongNewLiteral : @kvstore::@example2#d.spec_wf.1@ := by
  exact keyAscii

theorem wrongNewValid : @kvstore::@example2#d.refinement.1@ := by
  intros
  exact singletonValid 1 firstOK

theorem wrongNewResult : @kvstore::@example2#d.example.2@ := by
  intro bad
  have miss := congrFun bad.2.1.1 [107]
  change contents (singleton 1) [107] = none at miss
  rw [singletonView _ firstOK] at miss
  simp [Map.insert] at miss

private theorem sliceOK : 0 ≤ Makoto.Seq.len [107] ∧
    Makoto.Seq.len [107] ≤ 18446744073709551615 ∧ bytes [107] :=
  ⟨by decide, by decide, keyOK.2.2⟩

theorem getLiteral : @kvstore::@example3#d.spec_wf.1@ := by
  exact keyAscii

theorem getValid : @kvstore::@example3#d.refinement.1@ := by
  intros
  exact singletonValid 1 firstOK

theorem getShape : @kvstore::@example3#d.example.1@ := by
  refine ⟨bareSingleOK, sliceOK, ?_⟩
  intro _ w eq
  change some (lit 1) = some w at eq
  cases eq
  exact firstOK

theorem getDomain : @kvstore::@example3#d.example.2@ := by
  exact singletonValid 1 firstOK

theorem getUtf8 : @kvstore::@example3#d.example.3@ := by
  exact keyAscii

theorem getResult : @kvstore::@example3#d.example.4@ := by
  refine ⟨fun _ => ?_, fun bad => (bad rfl).elim⟩
  change Map.get (contents (singleton 1)) [107] = some [1]
  rw [singletonView _ firstOK]
  simp [Map.get, Map.insert]

theorem wrongGetLiteral : @kvstore::@example4#d.spec_wf.1@ := by
  exact keyAscii

theorem wrongGetValid : @kvstore::@example4#d.refinement.1@ := by
  intros
  exact singletonValid 1 firstOK

theorem wrongGetShape : @kvstore::@example4#d.example.1@ := by
  refine ⟨bareSingleOK, sliceOK, ?_⟩
  intro _ w eq
  change (none : Option (Vec Int)) = some w at eq
  contradiction

theorem wrongGetDomain : @kvstore::@example4#d.example.2@ := by
  exact singletonValid 1 firstOK

theorem wrongGetUtf8 : @kvstore::@example4#d.example.3@ := by
  exact keyAscii

theorem wrongGetResult : @kvstore::@example4#d.example.4@ := by
  intro bad
  have miss := bad.1 rfl
  change ¬ Set.contains (Map.dom (contents (singleton 1))) [107] = true at miss
  apply miss
  rw [singletonView _ firstOK]
  simp [Set.contains, Map.dom, Map.contains, Map.insert]

-- Both byte orders are well-formed. Only one of them extends the input
-- by appending 2, and the failure contract preserves the original vector.
private theorem pairOK (a b : Int) (ha : 0 ≤ a ∧ a ≤ 255) (hb : 0 ≤ b ∧ b ≤ 255) :
    vecOK ⟨[a, b], 2⟩ := by
  refine ⟨show (2 : Int) ≤ 2 by decide, show (2 : Int) ≤ 18446744073709551615 by decide, ?_⟩
  intro i lo hi
  change i < 2 at hi
  have idx : i = 0 ∨ i = 1 := by omega
  rcases idx with rfl | rfl
  · exact ha
  · exact hb

theorem appendShape : @kvstore::@example11#d.example.1@ := by
  exact ⟨firstOK, by decide, pairOK 1 2 (by decide) (by decide)⟩

theorem appendResult : @kvstore::@example11#d.example.2@ := by
  decide

theorem failedShape : @kvstore::@example12#d.example.1@ := by
  exact ⟨firstOK, by decide, firstOK⟩

theorem failedResult : @kvstore::@example12#d.example.2@ := by
  decide

theorem prependShape : @kvstore::@example13#d.example.1@ := by
  exact ⟨firstOK, by decide, pairOK 2 1 (by decide) (by decide)⟩

theorem prependResult : @kvstore::@example13#d.example.2@ := by
  decide

run_cmd do
  checkNativeProofAxioms ``bareEmptyOK
  checkNativeProofAxioms ``newValid
  checkNativeProofAxioms ``newResult
  checkNativeProofAxioms ``bareSingleOK
  checkNativeProofAxioms ``wrongNewLiteral
  checkNativeProofAxioms ``wrongNewValid
  checkNativeProofAxioms ``wrongNewResult
  checkNativeProofAxioms ``getLiteral
  checkNativeProofAxioms ``getValid
  checkNativeProofAxioms ``getShape
  checkNativeProofAxioms ``getDomain
  checkNativeProofAxioms ``getUtf8
  checkNativeProofAxioms ``getResult
  checkNativeProofAxioms ``wrongGetLiteral
  checkNativeProofAxioms ``wrongGetValid
  checkNativeProofAxioms ``wrongGetShape
  checkNativeProofAxioms ``wrongGetDomain
  checkNativeProofAxioms ``wrongGetUtf8
  checkNativeProofAxioms ``wrongGetResult
  checkNativeProofAxioms ``appendShape
  checkNativeProofAxioms ``appendResult
  checkNativeProofAxioms ``failedShape
  checkNativeProofAxioms ``failedResult
  checkNativeProofAxioms ``prependShape
  checkNativeProofAxioms ``prependResult

end
end NativeProof.StoreOrigin.PublicExamples
