import Makoto.Prelude
import Makoto.Proof.SeqSimp

/-! Sequence laws for A1's integer indices. Range hypotheses stay in the
integer vocabulary, so the caller can discharge them using path facts. -/

namespace Makoto.Seq

variable {α : Type}

@[makoto_seq] theorem len_nonneg (s : List α) : 0 ≤ len s := by
  exact Int.natCast_nonneg _

@[makoto_seq] theorem len_nil : len ([] : List α) = 0 := rfl

@[makoto_seq] theorem empty_eq_nil : (empty : List α) = [] := rfl

@[makoto_seq] theorem len_cons (a : α) (s : List α) : len (a :: s) = len s + 1 := rfl

@[makoto_seq] theorem len_replicate (n : Nat) (v : α) :
    len (List.replicate n v) = (n : Int) := by simp [len]

@[makoto_seq] theorem len_update (s : List α) (i : Int) (v : α) :
    len (update s i v) = len s := by
  unfold update
  split <;> simp [len]

@[makoto_seq] theorem len_subrange (s : List α) {a b : Int}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ len s) : len (subrange s a b) = b - a := by
  simp only [len, subrange, List.length_take, List.length_drop] at *
  omega

@[makoto_seq] theorem len_push (s : List α) (v : α) : len (push s v) = len s + 1 := by
  simp [len, push]

@[makoto_seq] theorem len_concat (s t : List α) : len (concat s t) = len s + len t := by
  simp [len, concat]

variable [Inhabited α]

theorem get_eq_getElem (s : List α) {i : Int} (h₀ : 0 ≤ i) (h : i < len s) :
    get s i = s[i.toNat]'(by unfold len at h; omega) := by
  simp [get, h₀, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
    (show i.toNat < s.length by unfold len at h; omega)]

@[makoto_seq] theorem get_nil (i : Int) : get ([] : List α) i = default := by
  simp [get]

/-- Outside the cells a lookup is the carrier default. -/
theorem get_of_neg (s : List α) {i : Int} (h : i < 0) : get s i = default := by
  simp [get, show ¬ 0 ≤ i by omega]

theorem get_of_len_le (s : List α) {i : Int} (h : len s ≤ i) : get s i = default := by
  unfold len at h
  simp [get, show 0 ≤ i by omega, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (show s.length ≤ i.toNat by omega)]

@[makoto_seq] theorem get_cons_zero (a : α) (s : List α) : get (a :: s) 0 = a := rfl

@[makoto_seq] theorem get_cons_pos (a : α) (s : List α) {i : Int} (hi : 0 < i) :
    get (a :: s) i = get s (i - 1) := by
  have hs : i.toNat = (i - 1).toNat + 1 := by omega
  simp only [get, if_pos (Int.le_of_lt hi), if_pos (show 0 ≤ i - 1 by omega)]
  rw [hs, List.getD_cons_succ]

/-- A symbolic lookup in a literal has one case per list cell. -/
@[makoto_seq low] theorem get_cons (a : α) (s : List α) (i : Int) :
    get (a :: s) i = if i = 0 then a else if 0 < i then get s (i - 1) else default := by
  by_cases h : i = 0
  · subst i
    simp [get_cons_zero]
  · by_cases hp : 0 < i
    · simp [h, hp, get_cons_pos a s hp]
    · simp [h, hp, get, show ¬ 0 ≤ i by omega]

@[makoto_seq] theorem get_replicate (n : Nat) (v : α) {i : Int}
    (hi : 0 ≤ i) (hn : i < (n : Int)) : get (List.replicate n v) i = v := by
  rw [get_eq_getElem _ hi (by simpa [len_replicate] using hn)]
  exact List.getElem_replicate _

@[makoto_seq] theorem get_update_hit (s : List α) (v : α) {i : Int}
    (h₀ : 0 ≤ i) (hi : i < len s) : get (update s i v) i = v := by
  rw [get_eq_getElem _ h₀ (by simpa only [len_update] using hi)]
  simp [update, h₀]

@[makoto_seq] theorem get_update_miss (s : List α) (v : α) {i j : Int}
    (hij : i ≠ j) : get (update s i v) j = get s j := by
  by_cases hi : 0 ≤ i
  · by_cases hj : 0 ≤ j
    · simp [get, update, hi, hj, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (show i.toNat ≠ j.toNat by omega)]
    · simp [get, hj]
  · simp [update, hi]

/-- Nested writes expose the bounds as ordinary subterms, so their lengths
simplify before the portfolio considers an undecided alias. -/
@[makoto_seq low] theorem get_update (s : List α) (v : α) (i j : Int) :
    get (update s i v) j = if i = j ∧ 0 ≤ i ∧ i < len s then v else get s j := by
  by_cases he : i = j
  · subst j
    by_cases h₀ : 0 ≤ i
    · by_cases hi : i < len s
      · simp [h₀, hi, get_update_hit s v h₀ hi]
      · have h : s.length ≤ i.toNat := by unfold len at hi; omega
        simp [h₀, hi, update, List.set_eq_of_length_le h]
    · simp [h₀, update]
  · simp [he, get_update_miss s v he]

@[makoto_seq] theorem get_subrange (s : List α) {a b i : Int}
    (ha : 0 ≤ a) (hi : 0 ≤ i) (hib : i < b - a) :
    get (subrange s a b) i = get s (a + i) := by
  have hs : (a + i).toNat = a.toNat + i.toNat := by omega
  simp [get, subrange, hi, show 0 ≤ a + i by omega, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt (show i.toNat < b.toNat - a.toNat by omega),
    List.getElem?_drop, hs]

@[makoto_seq] theorem get_concat_left (s t : List α) {i : Int} (hi : i < len s) :
    get (concat s t) i = get s i := by
  by_cases h₀ : 0 ≤ i
  · simp [concat, get, h₀, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show i.toNat < s.length by unfold len at hi; omega)]
  · simp [get, h₀]

@[makoto_seq] theorem get_concat_right (s t : List α) {i : Int} (hi : len s ≤ i) :
    get (concat s t) i = get t (i - len s) := by
  unfold len at *
  have h₀ : 0 ≤ i := by omega
  have he : (i - (s.length : Int)).toNat = i.toNat - s.length := by omega
  simp only [concat, get, if_pos h₀, if_pos (show 0 ≤ i - (s.length : Int) by omega),
    List.getD_eq_getElem?_getD, List.getElem?_append_right (show s.length ≤ i.toNat by omega), he]

@[makoto_seq] theorem get_push_prefix (s : List α) (v : α) {i : Int} (hi : i < len s) :
    get (push s v) i = get s i := get_concat_left s [v] hi

@[makoto_seq] theorem get_push_last (s : List α) (v : α) : get (push s v) (len s) = v := by
  change get (concat s [v]) (len s) = v
  rw [get_concat_right s [v] (Int.le_refl _), Int.sub_self, get_cons_zero]

theorem ext {s t : List α} (hl : len s = len t)
    (hg : ∀ i : Int, 0 ≤ i → i < len s → get s i = get t i) : s = t := by
  unfold len at hl
  apply List.ext_getElem (by omega)
  intro i hi hj
  have hb : (i : Int) < len s := by unfold len; omega
  have h := hg i (Int.natCast_nonneg _) hb
  simpa only [get_eq_getElem _ (Int.natCast_nonneg _) hb,
    get_eq_getElem _ (Int.natCast_nonneg _) (show (i : Int) < len t by unfold len; omega),
    Int.toNat_natCast] using h

/-- Reindex the integer interval guard generated for array elements. On closed
inputs the finite quantifier has a decision procedure that the kernel can reduce. -/
theorem forall_cells {lo hi : Int} {p : Int → Prop} :
    (∀ i, lo ≤ i → i < hi → p i) ↔
      ∀ k : Fin (hi - lo).toNat, p (lo + (k.val : Int)) := by
  constructor
  · intro h k
    have := k.isLt
    exact h _ (by omega) (by omega)
  · intro h i h₀ h₁
    have e : lo + ((i - lo).toNat : Int) = i := by omega
    exact e ▸ h ⟨(i - lo).toNat, by omega⟩

/-- The source bounded quantifier emits both inequalities as one premise. -/
theorem forall_cells_and {lo hi : Int} {p : Int → Prop} :
    (∀ i, lo ≤ i ∧ i < hi → p i) ↔
      ∀ k : Fin (hi - lo).toNat, p (lo + (k.val : Int)) := by
  simp only [and_imp, forall_cells]

end Makoto.Seq
