-- The literals in these examples have one byte. The two keys are distinct
-- ASCII scalars that select the same bucket.
namespace NativeProof.StoreOrigin.CollectionExamples
open MakotoPkg MakotoPkg.m_collections Makoto.V2
noncomputable section

private def lit (n : Int) : Vec Int := ⟨[n], 1⟩
private def blank : Vec Entry := ⟨[], 0⟩
private def item (n : Int) : Entry := ⟨m_string.sf_from_bytes (lit 65), lit n⟩
private def one (n : Int) : Vec Entry := ⟨[item n], 1⟩
private def layout (v : Vec Entry) : Buckets := ⟨[blank, v, blank, blank]⟩
private def single (n : Int) : Buckets := sf_singleton_table (m_string.sf_from_bytes (lit 65)) (lit n)
private def shapeOK (t : Buckets) := Makoto.Seq.len t.f_buckets = 4 ∧
    ∀ i : Int, 0 ≤ i → i < 4 → chainOK (Makoto.Seq.get t.f_buckets i)

private theorem byteOK (n : Int) (lo : 0 ≤ n) (hi : n ≤ 255) : vecOK (lit n) := by
  refine ⟨show (1 : Int) ≤ 1 by decide, show (1 : Int) ≤ 18446744073709551615 by decide, ?_⟩
  intro i a b
  change i < 1 at b
  rw [show i = 0 by omega]
  exact ⟨lo, hi⟩

private theorem ascii (n : Int) (lo : 0 ≤ n) (hi : n < 128) : m_string.sf_utf8 [n] := by
  have bs := (byteOK n lo (by omega)).2.2
  have w : m_string.sf_scalar_width [n] 0 = 1 := by
    simp [m_string.sf_scalar_width, Makoto.Seq.len, Makoto.Seq.get_cons_zero, hi]
  change m_string.sf_utf8_span [n] 0 1
  rw [m_string.sf_utf8_span, dif_pos ⟨bs, ⟨by decide, by decide⟩, show (1 : Int) ≤ 1 by decide⟩,
    dif_neg (by decide : (0 : Int) ≠ 1), dif_pos w, m_string.sf_utf8_span,
    dif_pos ⟨bs, ⟨by decide, by decide⟩, show (1 : Int) ≤ 1 by decide⟩, dif_pos (by decide : (0 : Int) + 1 = 1)]
  trivial

private theorem hashOne (n : Int) (lo : 0 ≤ n) (hi : n ≤ 255) :
    bucketOf [n] = n % 4 := by
  have bs := (byteOK n lo hi).2.2
  change sf_hash_prefix [n] 1 = _
  rw [sf_hash_prefix, dif_pos ⟨bs, by decide, show (1 : Int) ≤ 1 by decide⟩, dif_neg (by decide : (1 : Int) ≠ 0),
    sf_hash_prefix, dif_pos ⟨bs, by decide, show (1 : Int) - 1 ≤ 1 by decide⟩, dif_pos (by decide : (1 : Int) - 1 = 0)]
  change ((0 : Int) * 3 + n) % 4 = n % 4
  simp

private theorem bucketA : bucketOf [65] = 1 := by
  rw [hashOne _ (by decide) (by decide)]
  decide

private theorem placement (n : Int) : single n = layout (one n) := by
  unfold single sf_singleton_table
  have h := bucketA
  change sf_hash_prefix (m_string.sf_0737472696e673a3a537472696e673a3a76696577
      (m_string.sf_from_bytes (lit 65))) (Makoto.Seq.len
        (m_string.sf_0737472696e673a3a537472696e673a3a76696577 (m_string.sf_from_bytes (lit 65)))) = 1 at h
  rw [h, if_neg (by decide : (1 : Int) ≠ 0), if_pos rfl]
  rfl

private theorem blankOK : chainOK blank := by
  refine ⟨by decide, by decide, ?_⟩
  intro i lo hi
  change i < 0 at hi
  omega

private theorem oneOK (n : Int) (ok : vecOK (lit n)) : chainOK (one n) := by
  refine ⟨show (1 : Int) ≤ 1 by decide, show (1 : Int) ≤ 18446744073709551615 by decide, ?_⟩
  intro i lo hi
  change i < 1 at hi
  rw [show i = 0 by omega]
  exact ⟨byteOK 65 (by decide) (by decide), ok⟩

private theorem layoutOK (v : Vec Entry) (ok : chainOK v) : shapeOK (layout v) := by
  refine ⟨rfl, ?_⟩
  intro i lo hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases idx with rfl | rfl | rfl | rfl
  · exact blankOK
  · exact ok
  · exact blankOK
  · exact blankOK

private theorem layoutValid (v : Vec Entry) (ok : chainOK v) (placed : placeOK 1 v.elems) :
    sf_valid (layout v) := by
  have nil (b : Int) := (validLaw blank b blankOK).mpr (by simp [blank, placeOK])
  exact ⟨⟨⟨nil 0, (validLaw v 1 ok).mpr placed⟩, nil 2⟩, nil 3⟩

private theorem layoutContents (v : Vec Entry) (ok : chainOK v) :
    contents (layout v) = foldEntries v.elems Map.empty := by
  have nil (m : Table) (h : bounded m) : sf_include_entries blank (Makoto.Seq.len blank.elems) m = m :=
    includeLaw blank m blankOK h
  change sf_include_entries blank (Makoto.Seq.len blank.elems)
    (sf_include_entries blank (Makoto.Seq.len blank.elems)
      (sf_include_entries v (Makoto.Seq.len v.elems)
        (sf_include_entries blank (Makoto.Seq.len blank.elems) Map.empty))) = _
  rw [nil _ (entriesBounded _ _ _), nil _ (entriesBounded _ _ _), nil _ emptyBounded]
  exact includeLaw v _ ok emptyBounded

private theorem emptyOK : shapeOK sf_empty_table := layoutOK blank blankOK
private theorem emptyValid : sf_valid sf_empty_table :=
  layoutValid blank blankOK (by simp [blank, placeOK])
private theorem emptyView : contents sf_empty_table = Map.empty := layoutContents blank blankOK

private theorem singleOK (n : Int) (ok : vecOK (lit n)) : shapeOK (single n) := by
  rw [placement]
  exact layoutOK _ (oneOK n ok)

private theorem singleValid (n : Int) (ok : vecOK (lit n)) : sf_valid (single n) := by
  rw [placement]
  apply layoutValid _ (oneOK n ok)
  exact ⟨List.forall_mem_singleton.mpr bucketA, by simp [one]⟩

private theorem singleView (n : Int) (ok : vecOK (lit n)) :
    contents (single n) = Map.insert Map.empty [65] [n] := by
  rw [placement, layoutContents _ (oneOK n ok)]
  rfl

private theorem firstOK : vecOK (lit 1) := byteOK _ (by decide) (by decide)
private theorem secondOK : vecOK (lit 2) := byteOK _ (by decide) (by decide)

private theorem previous : Map.get (contents (single 1)) [65] = some [1] := by
  rw [singleView _ firstOK]
  simp [Map.get, Map.insert]

theorem emptyShape : @collections::@example1#d.example.1@ := by
  exact emptyOK

run_cmd do
  checkNativeProofAxioms ``emptyShape

theorem emptyContract : @collections::@example1#d.example.2@ := by
  exact ⟨emptyValid, emptyView⟩

run_cmd do
  checkNativeProofAxioms ``emptyContract

theorem nonemptyShape : @collections::@example2#d.example.1@ := by
  exact singleOK 1 firstOK

run_cmd do
  checkNativeProofAxioms ``nonemptyShape

theorem nonemptyContract : @collections::@example2#d.example.2@ := by
  intro bad
  have miss := congrFun bad.2 [65]
  change contents (single 1) [65] = none at miss
  have hit := previous
  change contents (single 1) [65] = some [1] at hit
  rw [hit] at miss
  contradiction

run_cmd do
  checkNativeProofAxioms ``nonemptyContract

theorem nonemptyLiteral1 : @collections::@example2#d.spec_wf.1@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``nonemptyLiteral1

theorem hitShape : @collections::@example3#d.example.1@ := by
  refine ⟨singleOK 1 firstOK, byteOK 65 (by decide) (by decide), ?_⟩
  intro _ w eq
  change some (lit 1) = some w at eq
  cases eq
  exact firstOK

run_cmd do
  checkNativeProofAxioms ``hitShape

theorem hitDomain : @collections::@example3#d.example.2@ := by
  exact singleValid 1 firstOK

run_cmd do
  checkNativeProofAxioms ``hitDomain

theorem hitResult : @collections::@example3#d.example.3@ := by
  exact ⟨fun _ => previous, fun bad => (bad rfl).elim⟩

run_cmd do
  checkNativeProofAxioms ``hitResult

theorem hitLiteral1 : @collections::@example3#d.spec_wf.1@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``hitLiteral1

theorem hitLiteral2 : @collections::@example3#d.spec_wf.2@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``hitLiteral2

theorem collisionShape : @collections::@example4#d.example.1@ := by
  refine ⟨singleOK 1 firstOK, byteOK 69 (by decide) (by decide), ?_⟩
  intro _ w eq
  change some (lit 1) = some w at eq
  cases eq
  exact firstOK

run_cmd do
  checkNativeProofAxioms ``collisionShape

theorem collisionDomain : @collections::@example4#d.example.2@ := by
  exact singleValid 1 firstOK

run_cmd do
  checkNativeProofAxioms ``collisionDomain

theorem collisionResult : @collections::@example4#d.example.3@ := by
  intro bad
  have found := bad.1 rfl
  change Map.get (contents (single 1)) [69] = some [1] at found
  rw [singleView _ firstOK] at found
  simp [Map.get, Map.insert, Map.empty] at found

run_cmd do
  checkNativeProofAxioms ``collisionResult

theorem collisionLiteral1 : @collections::@example4#d.spec_wf.1@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``collisionLiteral1

theorem collisionLiteral2 : @collections::@example4#d.spec_wf.2@ := by
  exact ascii 69 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``collisionLiteral2

theorem additionShape : @collections::@example5#d.example.1@ := by
  refine ⟨emptyOK, byteOK 65 (by decide) (by decide), firstOK, ?_, singleOK 1 firstOK⟩
  intro _ w eq
  change (none : Option (Vec Int)) = some w at eq
  contradiction

run_cmd do
  checkNativeProofAxioms ``additionShape

theorem additionDomain : @collections::@example5#d.example.2@ := by
  exact emptyValid

run_cmd do
  checkNativeProofAxioms ``additionDomain

theorem additionResult : @collections::@example5#d.example.3@ := by
  refine ⟨singleValid 1 firstOK, ⟨fun _ => ?_, fun bad => (bad rfl).elim⟩,
    ⟨fun _ => ?_, fun bad => (bad rfl).elim⟩⟩
  · change contents (single 1) = Map.insert (contents sf_empty_table) [65] [1]
    rw [singleView _ firstOK, emptyView]
  · change ¬ Set.contains (Map.dom (contents sf_empty_table)) [65] = true
    rw [emptyView]
    decide

run_cmd do
  checkNativeProofAxioms ``additionResult

theorem additionLiteral1 : @collections::@example5#d.spec_wf.1@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``additionLiteral1

theorem additionLiteral2 : @collections::@example5#d.spec_wf.2@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``additionLiteral2

theorem overwriteShape : @collections::@example6#d.example.1@ := by
  refine ⟨singleOK 1 firstOK, byteOK 65 (by decide) (by decide), secondOK, ?_, singleOK 2 secondOK⟩
  intro _ w eq
  change some (lit 1) = some w at eq
  cases eq
  exact firstOK

run_cmd do
  checkNativeProofAxioms ``overwriteShape

theorem overwriteDomain : @collections::@example6#d.example.2@ := by
  exact singleValid 1 firstOK

run_cmd do
  checkNativeProofAxioms ``overwriteDomain

theorem overwriteResult : @collections::@example6#d.example.3@ := by
  refine ⟨singleValid 2 secondOK, ⟨fun _ => ?_, fun bad => (bad rfl).elim⟩,
    ⟨fun _ => previous, fun bad => (bad rfl).elim⟩⟩
  change contents (single 2) = Map.insert (contents (single 1)) [65] [2]
  rw [singleView _ secondOK, singleView _ firstOK]
  funext q
  by_cases h : q = [65] <;> simp [Map.insert, h]

run_cmd do
  checkNativeProofAxioms ``overwriteResult

theorem overwriteLiteral1 : @collections::@example6#d.spec_wf.1@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``overwriteLiteral1

theorem overwriteLiteral2 : @collections::@example6#d.spec_wf.2@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``overwriteLiteral2

theorem overwriteLiteral3 : @collections::@example6#d.spec_wf.3@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``overwriteLiteral3

theorem wrongPriorShape : @collections::@example7#d.example.1@ := by
  refine ⟨singleOK 1 firstOK, byteOK 65 (by decide) (by decide), secondOK, ?_, singleOK 2 secondOK⟩
  intro _ w eq
  change some (lit 2) = some w at eq
  cases eq
  exact secondOK

run_cmd do
  checkNativeProofAxioms ``wrongPriorShape

theorem wrongPriorDomain : @collections::@example7#d.example.2@ := by
  exact singleValid 1 firstOK

run_cmd do
  checkNativeProofAxioms ``wrongPriorDomain

theorem wrongPriorResult : @collections::@example7#d.example.3@ := by
  intro bad
  have wrong := bad.2.2.1 rfl
  change Map.get (contents (single 1)) [65] = some [2] at wrong
  rw [previous] at wrong
  contradiction

run_cmd do
  checkNativeProofAxioms ``wrongPriorResult

theorem wrongPriorLiteral1 : @collections::@example7#d.spec_wf.1@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``wrongPriorLiteral1

theorem wrongPriorLiteral2 : @collections::@example7#d.spec_wf.2@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``wrongPriorLiteral2

theorem wrongPriorLiteral3 : @collections::@example7#d.spec_wf.3@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``wrongPriorLiteral3

theorem deletionShape : @collections::@example8#d.example.1@ := by
  refine ⟨singleOK 1 firstOK, byteOK 65 (by decide) (by decide), ?_, emptyOK⟩
  intro w eq
  change some (lit 1) = some w at eq
  cases eq
  exact firstOK

run_cmd do
  checkNativeProofAxioms ``deletionShape

theorem deletionDomain : @collections::@example8#d.example.2@ := by
  exact singleValid 1 firstOK

run_cmd do
  checkNativeProofAxioms ``deletionDomain

theorem deletionResult : @collections::@example8#d.example.3@ := by
  refine ⟨⟨emptyValid, ?_⟩, previous⟩
  change contents sf_empty_table = Map.remove (contents (single 1)) [65]
  rw [emptyView, singleView _ firstOK]
  funext q
  by_cases h : q = [65] <;> simp [Map.insert, Map.remove, Map.empty, h]

run_cmd do
  checkNativeProofAxioms ``deletionResult

theorem deletionLiteral1 : @collections::@example8#d.spec_wf.1@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``deletionLiteral1

theorem deletionLiteral2 : @collections::@example8#d.spec_wf.2@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``deletionLiteral2

theorem wrongMissShape : @collections::@example9#d.example.1@ := by
  refine ⟨singleOK 1 firstOK, byteOK 65 (by decide) (by decide), ?_, emptyOK⟩
  intro w eq
  change (none : Option (Vec Int)) = some w at eq
  contradiction

run_cmd do
  checkNativeProofAxioms ``wrongMissShape

theorem wrongMissDomain : @collections::@example9#d.example.2@ := by
  exact singleValid 1 firstOK

run_cmd do
  checkNativeProofAxioms ``wrongMissDomain

theorem wrongMissResult : @collections::@example9#d.example.3@ := by
  intro bad
  have miss := bad.2
  change ¬ Set.contains (Map.dom (contents (single 1))) [65] = true at miss
  apply miss
  rw [singleView _ firstOK]
  simp [Set.contains, Map.dom, Map.contains, Map.insert]

run_cmd do
  checkNativeProofAxioms ``wrongMissResult

theorem wrongMissLiteral1 : @collections::@example9#d.spec_wf.1@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``wrongMissLiteral1

theorem wrongMissLiteral2 : @collections::@example9#d.spec_wf.2@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``wrongMissLiteral2

end
end NativeProof.StoreOrigin.CollectionExamples
