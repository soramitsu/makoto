-- Prove the table update lemmas independently of their internal proof calls.
namespace NativeProof.StoreOrigin
open MakotoPkg MakotoPkg.m_collections Makoto.V2
noncomputable section

def writeAt (m : Table) (q : List Int) (w : Option (List Int)) : Table :=
  match w with
  | some v => Map.insert m q v
  | none => Map.remove m q

theorem readAt (m : Table) (q : List Int) (w : Option (List Int)) (j : List Int) :
    writeAt m q w j = if j = q then w else m j := by
  cases w <;> simp [writeAt, Map.insert, Map.remove]

-- No entry in an unrelated chain can change the query. Its writes
-- commute with the selected write, even for an absent result.
theorem otherFold (xs : List Entry) (m : Table) (q : List Int) (w : Option (List Int))
    (other : ∀ e ∈ xs, entryKey e ≠ q) :
    foldEntries xs m q = m q ∧
    foldEntries xs (writeAt m q w) = writeAt (foldEntries xs m) q w := by
  induction xs generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons e xs ih =>
    have ne := other e (by simp)
    have swap : putEntry (writeAt m q w) e = writeAt (putEntry m e) q w := by
      funext j
      by_cases h : j = q
      · subst j
        simp [putEntry, Map.insert, readAt, Ne.symm ne]
      · simp [putEntry, Map.insert, readAt, h]
    obtain ⟨keep, commute⟩ := ih (putEntry m e) (fun a ha => other a (List.mem_cons_of_mem _ ha))
    change foldEntries xs (putEntry m e) q = _ ∧
      foldEntries xs (putEntry (writeAt m q w) e) = writeAt (foldEntries xs (putEntry m e)) q w
    rw [swap, keep]
    exact ⟨by simp [putEntry, Map.insert, Ne.symm ne], commute⟩

abbrev chainAt (t : Buckets) (i : Int) := Makoto.Seq.get t.f_buckets i
abbrev extend (v : Vec Entry) := sf_include_entries v (Makoto.Seq.len v.elems)
abbrev placed (v : Vec Entry) (i : Int) := sf_chain_valid v (Makoto.Seq.len v.elems) i
abbrev rows (t : Buckets) (i : Int) := (chainAt t i).elems

def frame (t u : Buckets) (b : Int) : Prop :=
  ∀ i : Int, 0 ≤ i → i < 4 → b ≠ i → rows u i = rows t i

theorem fourRows (t u : Buckets) (b : Int)
    (a : b ≠ 0 → rows u 0 = rows t 0) (c : b ≠ 1 → rows u 1 = rows t 1)
    (d : b ≠ 2 → rows u 2 = rows t 2) (e : b ≠ 3 → rows u 3 = rows t 3) :
    frame t u b := by
  intro i lo hi ne
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases choices with rfl | rfl | rfl | rfl
  · exact a ne
  · exact c ne
  · exact d ne
  · exact e ne

def wellFormed (t : Buckets) : Prop :=
  Makoto.Seq.len t.f_buckets = 4 ∧ ∀ i : Int, 0 ≤ i → i < 4 → chainOK (chainAt t i)

def selected (b : Int) (q : List Int) (w : Option (List Int)) (xs ys : List Entry) : Prop :=
  ∀ m : Table, m q = none → placeOK b xs →
    placeOK b ys ∧ foldEntries ys m = writeAt (foldEntries xs m) q w

-- At the start of bucket i, the key is absent until the selected
-- bucket is processed. Afterwards the accumulated maps differ by w.
def progressAt (b : Int) (q : List Int) (w : Option (List Int)) (i : Int) (m n : Table) : Prop :=
  bounded m ∧ bounded n ∧ (if i ≤ b then n = m ∧ m q = none else n = writeAt m q w)

theorem advance (t u : Buckets) (b : Int) (q : List Int) (w : Option (List Int))
    (ok : wellFormed t) (after : wellFormed u) (kept : frame t u b) (hash : bucketOf q = b)
    (change : selected b q w (rows t b) (rows u b))
    (i : Int) (lo : 0 ≤ i) (hi : i < 4) (valid : placed (chainAt t i) i)
    {m n : Table} (prev : progressAt b q w i m n) :
    placed (chainAt u i) i ∧
      progressAt b q w (i+1) (extend (chainAt t i) m) (extend (chainAt u i) n) := by
  obtain ⟨bm, bn, step⟩ := prev
  have wf := ok.2 i lo hi
  have vb := after.2 i lo hi
  have old := (validLaw _ _ wf).mp valid
  unfold progressAt
  by_cases same : b = i
  · subst i
    rw [if_pos (Int.le_refl b)] at step
    obtain ⟨places, edits⟩ := change m step.2 old
    refine ⟨(validLaw _ _ vb).mpr places, entriesBounded _ _ _, entriesBounded _ _ _, ?_⟩
    unfold extend
    rw [includeLaw _ m wf bm, includeLaw _ n vb bn, if_neg (by omega), step.1]
    exact edits
  · have miss : (chainAt u i).elems = (chainAt t i).elems := kept i lo hi same
    refine ⟨(validLaw _ _ vb).mpr (by rw [miss]; exact old),
      entriesBounded _ _ _, entriesBounded _ _ _, ?_⟩
    unfold extend
    rw [includeLaw _ m wf bm, includeLaw _ n vb bn, miss]
    have other := otherFold (chainAt t i).elems m q w (by
      intro e mem eq
      exact same (hash.symm.trans ((congrArg bucketOf eq.symm).trans (old.1 e mem))))
    by_cases before : i ≤ b
    · rw [if_pos before] at step
      rw [if_pos (by omega), step.1]
      exact ⟨rfl, other.1.trans step.2⟩
    · rw [if_neg before] at step
      rw [if_neg (by omega), step]
      exact other.2

theorem tableWrite (t u : Buckets) (b : Int) (q : List Int) (w : Option (List Int))
    (ok : wellFormed t) (valid : sf_valid t) (lo : 0 ≤ b) (hi : b < 4)
    (after : wellFormed u) (kept : frame t u b) (hash : bucketOf q = b)
    (change : selected b q w (rows t b) (rows u b)) :
    sf_valid u ∧ contents u = writeAt (contents t) q w := by
  have start : progressAt b q w 0 Map.empty Map.empty :=
    ⟨emptyBounded, emptyBounded, by rw [if_pos lo]; exact ⟨rfl, rfl⟩⟩
  have next := advance t u b q w ok after kept hash change
  obtain ⟨a, ma⟩ := next 0 (by decide) (by decide) valid.1.1.1 start
  obtain ⟨c, mc⟩ := next 1 (by decide) (by decide) valid.1.1.2 ma
  obtain ⟨d, md⟩ := next 2 (by decide) (by decide) valid.1.2 mc
  obtain ⟨e, me⟩ := next 3 (by decide) (by decide) valid.2 md
  have eq := me.2.2
  rw [if_neg (by omega)] at eq
  exact ⟨⟨⟨⟨a, c⟩, d⟩, e⟩, eq⟩

-- An unsuccessful reserve may change capacity. Only the elements of
-- each well-formed vector contribute to the map and its invariant.
theorem unchangedRows (t u : Buckets) (ok : wellFormed t) (after : wellFormed u)
    (valid : sf_valid t)
    (a : rows t 0 = rows u 0) (b : rows t 1 = rows u 1)
    (c : rows t 2 = rows u 2) (d : rows t 3 = rows u 3) :
    sf_valid u ∧ contents u = contents t := by
  have next (i : Int) (lo : 0 ≤ i) (hi : i < 4) (old : placed (chainAt t i) i)
      (eq : (chainAt t i).elems = (chainAt u i).elems) {m n : Table}
      (previous : n = m) (base : bounded m) :
      placed (chainAt u i) i ∧ extend (chainAt u i) n = extend (chainAt t i) m := by
    have wf := ok.2 i lo hi
    have new := after.2 i lo hi
    refine ⟨(validLaw _ _ new).mpr ?_, ?_⟩
    · rw [← eq]
      exact (validLaw _ _ wf).mp old
    · unfold extend
      rw [previous, includeLaw _ _ new base, includeLaw _ _ wf base, eq]
  obtain ⟨v0, m0⟩ := next 0 (by decide) (by decide) valid.1.1.1 a rfl emptyBounded
  obtain ⟨v1, m1⟩ := next 1 (by decide) (by decide) valid.1.1.2 b m0 (entriesBounded _ _ _)
  obtain ⟨v2, m2⟩ := next 2 (by decide) (by decide) valid.1.2 c m1 (entriesBounded _ _ _)
  obtain ⟨v3, m3⟩ := next 3 (by decide) (by decide) valid.2 d m2 (entriesBounded _ _ _)
  exact ⟨⟨⟨⟨v0, v1⟩, v2⟩, v3⟩, m3⟩

theorem appendedRows (t u : Buckets) (b : Int) (e : Entry)
    (ok : wellFormed t) (after : wellFormed u) (valid : sf_valid t)
    (range : 0 ≤ b ∧ b < 4) (hash : bucketOf (entryKey e) = b)
    (miss : ¬ Set.contains (Map.dom (extend (chainAt t b) Map.empty)) (entryKey e) = true)
    (edit : rows u b = Makoto.Seq.push (rows t b) e) (kept : frame t u b) :
    sf_valid u ∧ contents u = Map.insert (contents t) (entryKey e) (entryVal e) := by
  apply tableWrite t u b _ (some (entryVal e)) ok valid range.1 range.2 after kept hash
  intro m _ old
  unfold extend Set.contains Map.dom Map.contains at miss
  rw [includeLaw _ _ (ok.2 b range.1 range.2) emptyBounded, Bool.not_eq_true,
    Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, foldNone] at miss
  rw [edit]
  exact appendLaw _ _ _ m old hash miss.1

theorem replacedRows (t u : Buckets) (b i : Int) (q val : List Int)
    (ok : wellFormed t) (after : wellFormed u) (valid : sf_valid t)
    (range : 0 ≤ b ∧ b < 4) (hash : bucketOf q = b)
    (pos : 0 ≤ i ∧ i < Makoto.Seq.len (rows t b))
    (hit : entryKey (Makoto.Seq.get (rows t b) i) = q)
    (same : entryKey (Makoto.Seq.get (rows u b) i) = q)
    (value : entryVal (Makoto.Seq.get (rows u b) i) = val)
    (edit : rows u b = Makoto.Seq.update (rows t b) i (Makoto.Seq.get (rows u b) i))
    (kept : frame t u b) :
    sf_valid u ∧ contents u = Map.insert (contents t) q val := by
  apply tableWrite t u b q (some val) ok valid range.1 range.2 after kept hash
  intro m _ old
  obtain ⟨l, r, split, put, _⟩ := splitAtEntry (rows t b) i pos.1 pos.2
  have law := replaceLaw b l r (Makoto.Seq.get (rows t b) i) (Makoto.Seq.get (rows u b) i)
    m (by rw [← split]; exact old) (same.trans hit.symm)
  rw [← split, ← put, hit, value] at law
  rw [edit]
  exact law

theorem removedRows (t u : Buckets) (q : List Int) (b i : Int)
    (ok : wellFormed t) (after : wellFormed u) (valid : sf_valid t)
    (range : 0 ≤ b ∧ b < 4) (hash : bucketOf q = b)
    (pos : 0 ≤ i ∧ i < Makoto.Seq.len (rows t b))
    (hit : entryKey (Makoto.Seq.get (rows t b) i) = q)
    (edit : rows u b = Makoto.Seq.concat (Makoto.Seq.subrange (rows t b) 0 i)
      (Makoto.Seq.subrange (rows t b) (i+1) (Makoto.Seq.len (rows t b))))
    (write : u.f_buckets = Makoto.Seq.update t.f_buckets b (chainAt u b)) :
    sf_valid u ∧ contents u = Map.remove (contents t) q := by
  have kept : frame t u b := by
    intro j _ _ ne
    unfold rows chainAt
    rw [write, Makoto.Seq.get_update_miss _ _ ne]
  apply tableWrite t u b q none ok valid range.1 range.2 after kept hash
  intro m prior old
  obtain ⟨l, r, split, _, remove⟩ := splitAtEntry (rows t b) i pos.1 pos.2
  have law := deleteLaw b l r (Makoto.Seq.get (rows t b) i) m
    (by rw [← split]; exact old) (by rw [hit]; exact prior)
  rw [← split, hit] at law
  rw [edit, remove]
  exact law

-- The statements below use only entry assumptions and the supplied
-- edit. In particular no conclusions from calls inside a proof are needed.
theorem unchangedValid : @collections::table_equal#d.lemma.1@ := by
  intro t u _ _ _ ok after valid a b c d
  intros
  exact (unchangedRows t u ok after valid a b c d).1

theorem unchangedView : @collections::table_equal#d.lemma.2@ := by
  intro t u _ _ _ ok after valid a b c d
  intros
  exact (unchangedRows t u ok after valid a b c d).2

theorem appendedValid : @collections::pushed_table#d.lemma.1@ := by
  intro t u b e _ _ _ _ _ ok after _ valid range hash miss edit f0 f1 f2 f3
  intros
  exact (appendedRows t u b e ok after valid range hash miss edit
    (fourRows t u b f0 f1 f2 f3)).1

theorem appendedView : @collections::pushed_table#d.lemma.2@ := by
  intro t u b e _ _ _ _ _ ok after _ valid range hash miss edit f0 f1 f2 f3
  intros
  exact (appendedRows t u b e ok after valid range hash miss edit
    (fourRows t u b f0 f1 f2 f3)).2

theorem replacedValid : @collections::replaced_table#d.lemma.1@ := by
  intro t u b i q v _ _ _ _ _ ok after _ _ valid range hash pos hit same value edit f0 f1 f2 f3
  intros
  exact (replacedRows t u b i q v ok after valid range hash pos.1 hit same value edit
    (fourRows t u b f0 f1 f2 f3)).1

theorem replacedView : @collections::replaced_table#d.lemma.2@ := by
  intro t u b i q v _ _ _ _ _ ok after _ _ valid range hash pos hit same value edit f0 f1 f2 f3
  intros
  exact (replacedRows t u b i q v ok after valid range hash pos.1 hit same value edit
    (fourRows t u b f0 f1 f2 f3)).2

theorem removedValid : @collections::erase_table#d.lemma.1@ := by
  intro t u q b i _ _ _ _ _ _ ok after _ valid range pos edit write
  intros
  exact (removedRows t u q b i ok after valid range.1 range.2 pos.1 pos.2 edit write).1

theorem removedView : @collections::erase_table#d.lemma.2@ := by
  intro t u q b i _ _ _ _ _ _ ok after _ valid range pos edit write
  intros
  exact (removedRows t u q b i ok after valid range.1 range.2 pos.1 pos.2 edit write).2

run_cmd do
  checkNativeProofAxioms ``unchangedValid
  checkNativeProofAxioms ``unchangedView
  checkNativeProofAxioms ``appendedValid
  checkNativeProofAxioms ``appendedView
  checkNativeProofAxioms ``replacedValid
  checkNativeProofAxioms ``replacedView
  checkNativeProofAxioms ``removedValid
  checkNativeProofAxioms ``removedView

end
end NativeProof.StoreOrigin
