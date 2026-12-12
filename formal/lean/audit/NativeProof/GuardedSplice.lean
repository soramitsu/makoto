import Makoto.Proof.Seq

/-! List write-back facts for the native linear/4 preparation rule.
The guard is shared by every edge in the alias chain, as in
`linear4/list_writes.rs`. The concrete call premises come from
`Ukehi::window_facts` (04 §9.12 H3). -/

namespace NativeProof.GuardedSplice
open Makoto.Seq

variable {α : Type}

/-- A1 §11.2, with integer bounds. -/
def splice (l : List α) (a b : Int) (m : List α) : List α :=
  l.take a.toNat ++ m ++ l.drop b.toNat

def window (l : List α) (a b : Int) : Prop :=
  0 ≤ a ∧ a ≤ b ∧ b ≤ len l

/-- Every guarded edge uses the very same proposition G, in either direction.
The walk also admits ordinary equalities, including the caller's write-back. -/
inductive Alias (G : Prop) : List α → List α → Prop where
  | direct {x y} : x = y → Alias G x y
  | guarded {x y} : (G → x = y) → Alias G x y
  | symm {x y} : Alias G x y → Alias G y x
  | trans {x y z} : Alias G x y → Alias G y z → Alias G x z

theorem Alias.eq_of_guard {G : Prop} {x y : List α} (path : Alias G x y) (g : G) : x = y := by
  induction path with
  | direct h => exact h
  | guarded h => exact h g
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable [Inhabited α]

/-- The length and three guarded reads of `prepare`. The integer index is
unrestricted. Negative and past-end reads agree at the carrier default. -/
theorem splice_facts (l m x : List α) (a b : Int)
    (path : Alias (window l a b) x (splice l a b m))
    (guard : 0 ≤ a ∧ a ≤ b ∧ b ≤ len l ∧ len m = b - a) :
    len x = len l ∧ ∀ j : Int,
      (j < a → get x j = get l j) ∧
      (a ≤ j ∧ j < b → get x j = get m (j - a)) ∧
      (b ≤ j → get x j = get l j) := by
  obtain ⟨ha, hab, hb, hm⟩ := guard
  rw [path.eq_of_guard ⟨ha, hab, hb⟩]
  let left := l.take a.toNat
  let right := l.drop b.toNat
  have hleft : len left = a := by
    simp only [left, len, List.length_take] at *
    omega
  have hmid : len (concat left m) = b := by rw [len_concat, hleft, hm]; omega
  change len (concat (concat left m) right) = len l ∧ _
  constructor
  · rw [len_concat, hmid]
    simp only [right, len, List.length_drop] at *
    omega
  intro j
  change (j < a → get (concat (concat left m) right) j = _) ∧
    (a ≤ j ∧ j < b → get (concat (concat left m) right) j = _) ∧
    (b ≤ j → get (concat (concat left m) right) j = _)
  refine ⟨?_, ?_, ?_⟩
  · intro hj
    rw [get_concat_left _ _ (by omega), get_concat_left _ _ (by omega)]
    by_cases hj₀ : 0 ≤ j
    · simp [left, Makoto.Seq.get, hj₀, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (show j.toNat < a.toNat by omega)]
    · simp [Makoto.Seq.get, hj₀]
  · rintro ⟨hja, hjb⟩
    rw [get_concat_left _ _ (by omega), get_concat_right _ _ (by omega), hleft]
  · intro hj
    rw [get_concat_right _ _ (by omega), hmid]
    have hj' : b.toNat + (j - b).toNat = j.toNat := by omega
    simp only [right, Makoto.Seq.get, if_pos (show 0 ≤ j - b by omega), if_pos (show 0 ≤ j by omega),
      List.getD_eq_getElem?_getD, List.getElem?_drop, hj']

/-- The H3 call, with post-call binder cw and caller local x. Neither
guarded equality is available until the exact window guard holds. -/
theorem h3 (l m cw x : List α) (a b : Int)
    (size : window l a b → len m = b - a)
    (write : window l a b → cw = splice l a b m) (caller : x = cw)
    (g : window l a b) :
    len x = len l ∧ ∀ j : Int,
      (j < a → get x j = get l j) ∧
      (a ≤ j ∧ j < b → get x j = get m (j - a)) ∧
      (b ≤ j → get x j = get l j) := by
  exact splice_facts l m x a b (.trans (.direct caller) (.guarded write))
    ⟨g.1, g.2.1, g.2.2, size g⟩

/-- Each out-of-bounds index returns the same default on both lists. -/
theorem outside (l m x : List α) (a b j : Int)
    (path : Alias (window l a b) x (splice l a b m))
    (guard : 0 ≤ a ∧ a ≤ b ∧ b ≤ len l ∧ len m = b - a)
    (out : j < 0 ∨ len l ≤ j) :
    get x j = default ∧ get l j = default := by
  have size := (splice_facts l m x a b path guard).1
  rcases out with neg | past
  · exact ⟨get_of_neg _ neg, get_of_neg _ neg⟩
  · exact ⟨get_of_len_le _ (by omega), get_of_len_le _ past⟩

end NativeProof.GuardedSplice
