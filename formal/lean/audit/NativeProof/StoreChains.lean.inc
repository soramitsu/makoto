-- Relate actual guarded folds to lists of entries before reasoning about edits.
namespace NativeProof.StoreOrigin
open MakotoPkg MakotoPkg.m_collections Makoto.V2
noncomputable section

abbrev Entry := m_prelude.T_028737472696e673a3a537472696e672c5665633c75383e29
abbrev Buckets := T_0486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e
abbrev entryKey (e : Entry) := m_string.sf_0737472696e673a3a537472696e673a3a76696577 e.f_0
abbrev entryVal (e : Entry) := e.f_1.elems
abbrev bucketOf (q : List Int) := sf_hash_prefix q (Makoto.Seq.len q)
abbrev contents := sf_0636f6c6c656374696f6e733a3a486173684d61703c737472696e673a3a537472696e672c5665633c75383e3e3a3a76696577

def placeOK (b : Int) (xs : List Entry) : Prop :=
  (∀ e ∈ xs, bucketOf (entryKey e) = b) ∧ (xs.map entryKey).Nodup

def putEntry (m : Table) (e : Entry) : Table := Map.insert m (entryKey e) (entryVal e)
def foldEntries (xs : List Entry) (m : Table) : Table := xs.foldl putEntry m

def vecOK (v : Vec Int) : Prop :=
  Makoto.Seq.len v.elems ≤ cap v ∧ cap v ≤ 18446744073709551615 ∧ bytes v.elems

def chainOK (v : Vec Entry) : Prop :=
  Makoto.Seq.len v.elems ≤ cap v ∧ cap v ≤ 18446744073709551615 ∧
    ∀ i : Int, 0 ≤ i → i < Makoto.Seq.len v.elems →
      vecOK (Makoto.Seq.get v.elems i).f_0.f_storage ∧ vecOK (Makoto.Seq.get v.elems i).f_1

theorem foldNone (xs : List Entry) (m : Table) (q : List Int) :
    foldEntries xs m q = none ↔ q ∉ xs.map entryKey ∧ m q = none := by
  induction xs generalizing m with
  | nil => simp [foldEntries]
  | cons e xs ih =>
    change foldEntries xs (putEntry m e) q = none ↔ _
    rw [ih, List.map_cons, List.mem_cons]
    by_cases h : q = entryKey e <;> simp [putEntry, Map.insert, h]

-- A subsequent chain cannot distinguish two inputs that agree at the queried key.
private theorem foldAt (xs : List Entry) (m n : Table) (q : List Int)
    (atKey : m q = n q) : foldEntries xs m q = foldEntries xs n q := by
  induction xs generalizing m n with
  | nil => exact atKey
  | cons e xs ih =>
    change foldEntries xs (putEntry m e) q = foldEntries xs (putEntry n e) q
    apply ih
    by_cases h : q = entryKey e
    · simp only [putEntry, Map.insert, if_pos h]
    · simp only [putEntry, Map.insert, if_neg h, atKey]

private theorem foldAbsent (xs : List Entry) (m : Table) (q : List Int)
    (miss : q ∉ xs.map entryKey) : foldEntries xs m q = m q := by
  induction xs generalizing m with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at miss
    change foldEntries xs (putEntry m e) q = m q
    rw [ih _ miss.2]
    simp only [putEntry, Map.insert, if_neg miss.1]

private theorem foldSplit (l r : List Entry) (e : Entry) (m : Table) :
    foldEntries (l ++ e :: r) m = foldEntries r (putEntry (foldEntries l m) e) := by
  simp only [foldEntries, List.foldl_append, List.foldl_cons]

-- Uniqueness rules out another occurrence on either side of the edited entry.
private theorem editKeys (b : Int) (l r : List Entry) (e : Entry)
    (ok : placeOK b (l ++ e :: r)) :
    entryKey e ∉ l.map entryKey ∧ entryKey e ∉ r.map entryKey ∧ placeOK b (l ++ r) := by
  have u := ok.2
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at u
  refine ⟨fun hx => u.2.2 _ hx _ (List.mem_cons_self ..) rfl, u.2.1.1, ?_, ?_⟩
  · intro x hx
    apply ok.1 x
    rcases List.mem_append.mp hx with hl | hr
    · exact List.mem_append.mpr (.inl hl)
    · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hr))
  · rw [List.map_append, List.nodup_append]
    exact ⟨u.1, u.2.1.2, fun a ha c hc => u.2.2 a ha c (List.mem_cons_of_mem _ hc)⟩

theorem replaceLaw (b : Int) (l r : List Entry) (e f : Entry) (m : Table)
    (ok : placeOK b (l ++ e :: r)) (same : entryKey f = entryKey e) :
    placeOK b (l ++ f :: r) ∧
    foldEntries (l ++ f :: r) m =
      Map.insert (foldEntries (l ++ e :: r) m) (entryKey e) (entryVal f) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hl | hr
    · exact ok.1 x (List.mem_append.mpr (.inl hl))
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [same]
      exact ok.1 e (List.mem_append.mpr (.inr (List.mem_cons_self ..)))
    · exact ok.1 x (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hr)))
  · simpa only [List.map_append, List.map_cons, same] using ok.2
  · funext q
    rw [foldSplit, foldSplit]
    by_cases h : q = entryKey e
    · subst q
      rw [foldAbsent _ _ _ (editKeys b l r e ok).2.1]
      simp [putEntry, Map.insert, same]
    · simp only [Map.insert, if_neg h]
      apply foldAt
      simp only [putEntry, Map.insert, same, if_neg h]

theorem deleteLaw (b : Int) (l r : List Entry) (e : Entry) (m : Table)
    (ok : placeOK b (l ++ e :: r)) (prior : m (entryKey e) = none) :
    placeOK b (l ++ r) ∧
    foldEntries (l ++ r) m = Map.remove (foldEntries (l ++ e :: r) m) (entryKey e) := by
  obtain ⟨left, right, valid⟩ := editKeys b l r e ok
  refine ⟨valid, ?_⟩
  funext q
  have join : foldEntries (l ++ r) m = foldEntries r (foldEntries l m) := by
    simp only [foldEntries, List.foldl_append]
  rw [join, foldSplit]
  by_cases h : q = entryKey e
  · subst q
    rw [foldAbsent _ _ _ right, foldAbsent _ _ _ left, prior]
    simp [Map.remove]
  · simp only [Map.remove, if_neg h]
    apply foldAt
    simp only [putEntry, Map.insert, if_neg h]

theorem appendLaw (b : Int) (l : List Entry) (e : Entry) (m : Table)
    (ok : placeOK b l) (h : bucketOf (entryKey e) = b) (miss : entryKey e ∉ l.map entryKey) :
    placeOK b (l ++ [e]) ∧
    foldEntries (l ++ [e]) m = Map.insert (foldEntries l m) (entryKey e) (entryVal e) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hl | he
    · exact ok.1 x hl
    · obtain rfl := List.mem_singleton.mp he
      exact h
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨ok.2, by simp, ?_⟩
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    exact fun eq => miss (eq ▸ hx)
  · simp only [foldEntries, List.foldl_append, List.foldl_cons, List.foldl_nil, putEntry]

-- A positive count reads the last element of its prefix. The count bound
-- makes this an actual list element, never the default of an invalid read.
private theorem takeEntry (v : Vec Entry) (n : Nat) (h : n < v.elems.length) :
    v.elems.take (n + 1) = v.elems.take n ++ [Makoto.Seq.get v.elems n] := by
  have inside : (n : Int) < Makoto.Seq.len v.elems := by unfold Makoto.Seq.len; omega
  rw [List.take_succ_eq_append_getElem h,
    Makoto.Seq.get_eq_getElem _ (Int.natCast_nonneg n) inside]
  simp

private theorem includePrefix (v : Vec Entry) (m : Table) (ok : chainOK v) (base : bounded m)
    (n : Nat) (h : n ≤ v.elems.length) :
    sf_include_entries v n m = foldEntries (v.elems.take n) m := by
  induction n with
  | zero =>
    rw [sf_include_entries, dif_pos ⟨⟨ok, base⟩, by decide, Makoto.Seq.len_nonneg _⟩, dif_pos (show ((0 : Nat) : Int) = 0 by rfl)]
    rfl
  | succ n ih =>
    have hi : (↑(n+1) : Int) ≤ Makoto.Seq.len v.elems := by unfold Makoto.Seq.len; omega
    have pred : (↑(n+1) : Int) - 1 = n := by omega
    rw [sf_include_entries, dif_pos ⟨⟨ok, base⟩, Int.natCast_nonneg _, hi⟩,
      dif_neg (show (↑(n+1) : Int) ≠ 0 by omega), pred, ih (by omega),
      takeEntry v n h]
    unfold foldEntries
    rw [List.foldl_append]
    rfl

theorem includeLaw (v : Vec Entry) (m : Table) (ok : chainOK v) (base : bounded m) :
    sf_include_entries v (Makoto.Seq.len v.elems) m = foldEntries v.elems m := by
  simpa only [List.take_length] using includePrefix v m ok base v.elems.length (by omega)

private theorem nodupLast (xs : List (List Int)) (q : List Int) :
    (xs ++ [q]).Nodup ↔ q ∉ xs ∧ xs.Nodup := by
  rw [List.nodup_append]
  constructor
  · rintro ⟨uniq, _, disjoint⟩
    exact ⟨fun hit => disjoint q hit q (by simp) rfl, uniq⟩
  · rintro ⟨fresh, uniq⟩
    refine ⟨uniq, by simp, ?_⟩
    intro x hx y hy same
    have last := List.mem_singleton.mp hy
    exact fresh (by simpa only [same, last] using hx)

private theorem placeLast (b : Int) (xs : List Entry) (e : Entry) :
    placeOK b (xs ++ [e]) ↔
      (bucketOf (entryKey e) = b ∧ entryKey e ∉ xs.map entryKey) ∧ placeOK b xs := by
  rw [placeOK, List.forall_mem_append, List.forall_mem_singleton, List.map_append,
      List.map_singleton, nodupLast]
  constructor
  · rintro ⟨⟨rest, last⟩, fresh, uniq⟩
    exact ⟨⟨last, fresh⟩, rest, uniq⟩
  · rintro ⟨⟨last, fresh⟩, rest, uniq⟩
    exact ⟨⟨rest, last⟩, fresh, uniq⟩

private theorem guardedAnd (p q : Prop) [Decidable p] :
    (if _ : p then q else False) ↔ p ∧ q := by
  by_cases h : p <;> simp [h]

private theorem missingEntry (xs : List Entry) (q : List Int) :
    (¬ Set.contains (Map.dom (foldEntries xs Map.empty)) q = true) ↔ q ∉ xs.map entryKey := by
  unfold Set.contains Map.dom Map.contains
  rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none, foldNone]
  exact and_iff_left rfl

private theorem validPrefix (v : Vec Entry) (b : Int) (ok : chainOK v)
    (n : Nat) (h : n ≤ v.elems.length) :
    sf_chain_valid v n b ↔ placeOK b (v.elems.take n) := by
  induction n with
  | zero =>
    rw [sf_chain_valid, dif_pos ⟨ok, by decide, Makoto.Seq.len_nonneg _⟩, dif_pos (show ((0 : Nat) : Int) = 0 by rfl)]
    simp [placeOK]
  | succ n ih =>
    have hi : (↑(n+1) : Int) ≤ Makoto.Seq.len v.elems := by unfold Makoto.Seq.len; omega
    have pred : (↑(n+1) : Int) - 1 = n := by omega
    rw [sf_chain_valid, dif_pos ⟨ok, Int.natCast_nonneg _, hi⟩,
      dif_neg (show (↑(n+1) : Int) ≠ 0 by omega), pred, takeEntry v n h, placeLast]
    simp only [guardedAnd, includePrefix v Map.empty ok emptyBounded n (by omega),
      missingEntry, ih (by omega)]

theorem validLaw (v : Vec Entry) (b : Int) (ok : chainOK v) :
    sf_chain_valid v (Makoto.Seq.len v.elems) b ↔ placeOK b v.elems := by
  simpa only [List.take_length] using validPrefix v b ok v.elems.length (by omega)

run_cmd do
  checkNativeProofAxioms ``includeLaw
  checkNativeProofAxioms ``validLaw

-- The same split witnesses both a write to the selected slot and removal of it.
theorem splitAtEntry (xs : List Entry) (i : Int) (lo : 0 ≤ i) (hi : i < Makoto.Seq.len xs) :
    ∃ l r : List Entry,
      xs = l ++ Makoto.Seq.get xs i :: r ∧
      (∀ f : Entry, list_set xs i f = l ++ f :: r) ∧
      Makoto.Seq.concat (Makoto.Seq.subrange xs 0 i)
        (Makoto.Seq.subrange xs (i+1) (Makoto.Seq.len xs)) = l ++ r := by
  unfold Makoto.Seq.len at hi
  have ib : i.toNat < xs.length := by omega
  refine ⟨xs.take i.toNat, xs.drop (i.toNat + 1), ?_, ?_, ?_⟩
  · have eq := (List.take_append_drop (i.toNat + 1) xs).symm
    rw [List.take_succ_eq_append_getElem ib, List.append_assoc] at eq
    simp only [Makoto.Seq.get, if_pos lo, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem ib, Option.getD_some]
    exact eq
  · intro f
    simp [list_set, Makoto.Seq.update, lo, ib, List.set_eq_take_append_cons_drop]
  · have succ : (i + 1).toNat = i.toNat + 1 := by omega
    simp [Makoto.Seq.concat, Makoto.Seq.subrange, Makoto.Seq.len, succ, ← List.drop_take]

end
end NativeProof.StoreOrigin
