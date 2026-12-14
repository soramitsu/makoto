import audit.NativeProof.ServicePrelude
import audit.NativeProof.WellFormedSource

/-!
Range rules for Ukehi's structural data fragment and symbolic map lookups
in record paths. The predicates are the generated implicit domains, with
abstract fields represented by refinements.
These proofs assume that the checked source shapes, projections, branch
expressions and recursive equations are those of the original goal. They
do not certify the Rust traversal or its matching of scoped terms.
-/
namespace NativeProof.StructuralWf

open WellFormedTypes WellFormedSource Makoto.V2 Makoto.Seq
open scoped Classical

variable {α β σ : Type} {wide : Bool} {a : Shape α} {b : Shape β}

theorem empty : implicitDomain wide (.map a b) Map.empty := by
  rw [implicitDomain, ServicePrelude.empty_domain]
  exact ⟨ServicePrelude.empty_finite, fun _ _ h => nomatch h⟩

theorem insert {m : α → Option β} {k : α} {v : β}
    (hm : implicitDomain wide (.map a b) m)
    (hk : implicitDomain wide a k) (hv : implicitDomain wide b v) :
    implicitDomain wide (.map a b) (Map.insert m k v) := by
  rw [implicitDomain] at hm ⊢
  rw [ServicePrelude.insert_domain]
  refine ⟨ServicePrelude.insert_finite hm.1 k, ?_⟩
  intro j w found
  rw [ServicePrelude.lookup_insert] at found
  split at found
  · subst j
    cases found
    exact ⟨hk, hv⟩
  · exact hm.2 j w found

/-- Deletion cannot introduce an entry, even when the key is out of range. -/
theorem remove {m : α → Option β} (hm : implicitDomain wide (.map a b) m) (k : α) :
    implicitDomain wide (.map a b) (Map.remove m k) := by
  rw [implicitDomain] at hm ⊢
  rw [ServicePrelude.remove_domain]
  refine ⟨ServicePrelude.remove_finite hm.1 k, ?_⟩
  intro j w found
  rw [ServicePrelude.lookup_remove] at found
  split at found
  · contradiction
  · exact hm.2 j w found

/- The symbolic lookup rules use equality or disequality of the two keys
on the current path. Neither finiteness nor a choice of key encoding is
needed. An unknown comparison leaves the lookup expression unreduced. -/
section Lookup
variable {m : α → Option β} {written read : α}

theorem lookup_empty (k : α) : Map.get (@Map.empty α β) k = none := rfl

theorem lookup_insert_eq (v : β) (same : read = written) :
    Map.get (Map.insert m written v) read = some v := by
  rw [ServicePrelude.lookup_insert, if_pos same]

theorem lookup_insert_ne (v : β) (other : read ≠ written) :
    Map.get (Map.insert m written v) read = Map.get m read := by
  rw [ServicePrelude.lookup_insert, if_neg other]

theorem lookup_remove_eq (same : read = written) :
    Map.get (Map.remove m written) read = none := by
  rw [ServicePrelude.lookup_remove, if_pos same]

theorem lookup_remove_ne (other : read ≠ written) :
    Map.get (Map.remove m written) read = Map.get m read := by
  rw [ServicePrelude.lookup_remove, if_neg other]

theorem contains_domain (map : α → Option β) (k : α) :
    Set.contains (Map.dom map) k = (Map.get map k).isSome := rfl

theorem empty_has_no_key (k : α) :
    ¬ (Set.contains (Map.dom (@Map.empty α β)) k = true) := by
  rw [contains_domain, lookup_empty]
  exact Bool.false_ne_true

theorem other_key_stays_absent (v : β) (other : written ≠ read)
    (absent : ¬ (Set.contains (Map.dom m) read = true)) :
    ¬ (Set.contains (Map.dom (Map.insert m written v)) read = true) := by
  rw [contains_domain, lookup_insert_ne v (Ne.symm other)]
  exact absent

/-- A distinct name for the read key cannot justify the previous rule. -/
theorem inserted_key_present (v : β) (same : read = written) :
    Set.contains (Map.dom (Map.insert m written v)) read = true := by
  rw [contains_domain, lookup_insert_eq v same]
  rfl

end Lookup

theorem conditional (p : Prop) [Decidable p] {x y : α}
    (hx : implicitDomain wide a x) (hy : implicitDomain wide a y) :
    implicitDomain wide a (if p then x else y) := by
  split <;> assumption

theorem option_match {x : Option α} {yes : α → β} {no : β}
    (hx : implicitDomain wide (.option a) x)
    (hs : ∀ u, implicitDomain wide a u → implicitDomain wide b (yes u))
    (hn : implicitDomain wide b no) :
    implicitDomain wide b (match x with | some u => yes u | none => no) := by
  rw [implicitDomain] at hx
  cases x with
  | none => exact hn
  | some u => exact hs u (hx u rfl)

theorem field (project : σ → α) (rest : Shape σ) (x : σ) :
    implicitDomain wide (.field project a rest) x ↔
      implicitDomain wide a (project x) ∧ implicitDomain wide rest x := by
  rw [implicitDomain]

/- A literal fixes the list of expressions. Their values may depend on
the current environment, represented by an arbitrary interpretation. -/
theorem literal_length (eval : α → β) (xs : List α) :
    Makoto.Seq.len (xs.map eval) = (xs.length : Int) := by
  simp only [Makoto.Seq.len, List.length_map]

/-- Selecting the expression before evaluation gives exactly the value
of the indexed cell. The bounds exclude both default cases. -/
theorem literal_get [Inhabited β] (eval : α → β) (xs : List α) {i : Int}
    (lo : 0 ≤ i) (hi : i < (xs.length : Int)) :
    Makoto.Seq.get (xs.map eval) i = eval (xs[i.toNat]'(by omega)) := by
  have bound : i < Makoto.Seq.len (xs.map eval) := by rwa [literal_length]
  rw [get_eq_getElem _ lo bound, List.getElem_map]

section
variable [Inhabited α]

theorem literal {xs : List α} (h : ∀ x ∈ xs, implicitDomain wide a x) :
    implicitDomain wide (.seq a) xs := by
  rw [implicitDomain]
  intro i lo hi
  rw [get_eq_getElem xs lo hi]
  exact h _ (List.getElem_mem _)

theorem array {xs : List α} {n : Nat} (size : xs.length = n) :
    implicitDomain wide (.array a n) xs ↔ implicitDomain wide (.seq a) xs := by
  simp [implicitDomain, len, size]

theorem vector {xs : List α} (limit : xs.length ≤ 32768)
    (h : implicitDomain wide (.seq a) xs) :
    implicitDomain wide (.vector a) ⟨xs, xs.length⟩ := by
  simp only [implicitDomain] at h ⊢
  exact ⟨Int.le_refl _, by change (xs.length : Int) ≤ _; omega, h⟩

theorem view {v : Vec α} (h : implicitDomain wide (.vector a) v) :
    implicitDomain wide (.seq a) v.elems := by
  simp only [implicitDomain] at h ⊢
  exact h.2.2

theorem get_total {xs : List α} (h : implicitDomain wide (.seq a) xs)
    (fallback : implicitDomain wide a default) (i : Int) :
    implicitDomain wide a (get xs i) := by
  by_cases lo : 0 ≤ i
  · by_cases hi : i < len xs
    · rw [implicitDomain] at h
      exact h i lo hi
    · rw [get_of_len_le xs (by omega)]
      exact fallback
  · rw [get_of_neg xs (by omega)]
    exact fallback

theorem empty_sequence : implicitDomain wide (.seq a) default := literal (xs := []) (by simp)

theorem empty_array : implicitDomain wide (.array a 0) default :=
  (array rfl).mpr empty_sequence

theorem empty_vector : implicitDomain wide (.vector a) default :=
  vector (xs := []) (Nat.zero_le _) empty_sequence

end

theorem empty_option : implicitDomain wide (.option a) default := by
  rw [implicitDomain]
  exact fun _ h => nomatch h

theorem empty_map : implicitDomain wide (.map a b) default := empty

theorem machine_default (w : Word) : implicitDomain wide (.machine w) default := by
  rw [implicitDomain]
  cases w <;> decide

/-- Restore an optional previous value as its sequence view. -/
theorem restore [Inhabited β] {m : α → Option (List β)} {k : α} {prev : Option (Vec β)}
    (hm : implicitDomain wide (.map a (.seq b)) m) (hk : implicitDomain wide a k)
    (hp : implicitDomain wide (.option (.vector b)) prev) :
    implicitDomain wide (.map a (.seq b))
      (match prev with
       | some v => Map.insert m k v.elems
       | none => Map.remove m k) := by
  have h := option_match (yes := fun v : Vec β => Map.insert m k v.elems) hp
    (fun _ hv => insert hm hk (view hv)) (remove hm k)
  cases prev <;> exact h

/-- A recursive call needs no domain evidence at its call site. The
guard in its equation protects the body, including all input ranges. -/
theorem guarded_fold (rank : σ → Nat) (guard : σ → Prop) (f body : σ → α → Option β)
    (equation : ∀ x, f x = if _h : guard x then body x else Map.empty)
    (step : ∀ x, guard x →
      (∀ y, rank y < rank x → implicitDomain wide (.map a b) (f y)) →
      implicitDomain wide (.map a b) (body x)) (x : σ) :
    implicitDomain wide (.map a b) (f x) := by
  induction x using (measure rank).wf.induction with
  | h x ih =>
    rw [equation x]
    split
    · exact step x ‹_› ih
    · exact empty

section Entries

variable [Inhabited α] [Inhabited β]

/-- The two projected vectors in a table entry. -/
def entry (k : Shape α) (v : Shape β) : Shape (Vec α × Vec β) :=
  .field Prod.fst (.vector k) (.field Prod.snd (.vector v) (.unrestricted _))

private theorem components {e : Vec α × Vec β} :
    implicitDomain wide (entry a b) e ↔
      implicitDomain wide (.vector a) e.1 ∧ implicitDomain wide (.vector b) e.2 := by
  unfold entry
  rw [field, field, implicitDomain.eq_1]
  simp only [and_true]

noncomputable def includeBody (entries : Vec (Vec α × Vec β)) (base : List α → Option (List β))
    (f : Int → List α → Option (List β)) (n : Int) : List α → Option (List β) :=
  if n = 0 then base else
    let e := get entries.elems (n - 1)
    Map.insert (f (n - 1)) e.1.elems e.2.elems

/-- The raw expression is checked outside the guard. Even the two projections
from an out-of-range entry have well-formed, empty sequence views. -/
theorem include_body {entries : Vec (Vec α × Vec β)} {base : List α → Option (List β)}
    {f : Int → List α → Option (List β)} {n : Int}
    (he : implicitDomain wide (.vector (entry a b)) entries)
    (hb : implicitDomain wide (.map (.seq a) (.seq b)) base)
    (ih : n ≠ 0 → implicitDomain wide (.map (.seq a) (.seq b)) (f (n - 1))) :
    implicitDomain wide (.map (.seq a) (.seq b)) (includeBody entries base f n) := by
  unfold includeBody
  split
  · exact hb
  · have fallback : implicitDomain wide (entry a b) default :=
      components.mpr ⟨empty_vector, empty_vector⟩
    have e := components.mp (get_total (view he) fallback (n - 1))
    exact insert (ih ‹_›) (view e.1) (view e.2)

theorem include_entries (entries : Vec (Vec α × Vec β)) (base : List α → Option (List β))
    (f : Int → List α → Option (List β)) (guard : Int → Prop)
    (equation : ∀ n, f n = if _h : guard n then includeBody entries base f n else Map.empty)
    (domain : ∀ n, guard n →
      implicitDomain wide (.vector (entry a b)) entries ∧
      implicitDomain wide (.map (.seq a) (.seq b)) base ∧ 0 ≤ n) (n : Int) :
    implicitDomain wide (.map (.seq a) (.seq b)) (f n) := by
  refine guarded_fold (fun i : Int => (i + 1).toNat) guard f _ equation ?_ n
  intro i h ih
  obtain ⟨he, hb, lo⟩ := domain i h
  exact include_body he hb (fun nz => ih (i - 1) (by dsimp only; omega))

end Entries

/-- A linked replay may change the entire accumulator. It recurses on a
smaller history only inside the guard. The empty-history case is the only
one that returns the input map directly. -/
theorem replay (tail : σ → Option σ) (step : (α → Option β) → σ → α → Option β)
    (rank : Option σ → Nat) (guard : (α → Option β) → Option σ → Prop)
    (f : (α → Option β) → Option σ → α → Option β)
    (equation : ∀ m u, f m u = if _h : guard m u then
      match u with
      | none => m
      | some s => f (step m s) (tail s)
      else Map.empty)
    (base : ∀ m, guard m none → implicitDomain wide (.map a b) m)
    (decrease : ∀ m s, guard m (some s) → rank (tail s) < rank (some s))
    (m : α → Option β) (u : Option σ) :
    implicitDomain wide (.map a b) (f m u) := by
  induction u using (measure rank).wf.induction generalizing m with
  | h u ih =>
    rw [equation m u]
    split
    · rename_i h
      cases u with
      | none => exact base m h
      | some s => exact ih (tail s) (decrease m s h) (step m s)
    · exact empty

/-- Once recursive calls are known to be total, the raw replay body requires
only an input map in range. There is no guard on the history here. -/
theorem replay_body (tail : σ → Option σ) (step : (α → Option β) → σ → α → Option β)
    {f : (α → Option β) → Option σ → α → Option β}
    (total : ∀ m u, implicitDomain wide (.map a b) (f m u))
    {m : α → Option β} (hm : implicitDomain wide (.map a b) m) (u : Option σ) :
    implicitDomain wide (.map a b)
      (match u with
       | none => m
       | some s => f (step m s) (tail s)) := by
  cases u with
  | none => exact hm
  | some s => exact total _ _

/-- Dropping the key check would admit a bad singleton, despite its finite domain. -/
theorem bad_key :
    ¬ implicitDomain wide (.map .natural (.unrestricted Int))
      (Map.insert Map.empty (-1) 3) := by
  intro h
  rw [implicitDomain] at h
  have bad := (h.2 (-1) 3 (by simp [Map.get, Map.insert])).1
  rw [implicitDomain] at bad
  omega

/-- Indexing a valid sequence need not yield a valid positive-length array. -/
theorem bad_default :
    implicitDomain wide (.seq (.array (.machine .u8) 1)) [] ∧
    ¬ implicitDomain wide (.array (.machine .u8) 1) (get ([] : List (List Int)) 0) := by
  refine ⟨empty_sequence, ?_⟩
  rw [get_nil, implicitDomain]
  exact fun h => (by decide : len (default : List Int) ≠ (1 : Nat)) h.1

/-- Even a valid machine default can violate a refinement. -/
theorem bad_refinement :
    ¬ implicitDomain wide (.refined (.machine .u8) (fun x => 0 < x))
        (get ([] : List Int) (-1)) := by
  rw [get_nil, implicitDomain]
  exact fun h => (Int.lt_irrefl 0) h.2

end NativeProof.StructuralWf
