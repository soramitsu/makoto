import Makoto.Proof.Seq
import Makoto.Proof.Termination

/-! Statements use the actual pinned Makoto prelude constants occurring in
Ukehi goals. No assumptions are made about sequence contents or index range. -/
namespace NativeProof.Source
open Makoto.Seq

def init (s : List Int) := subrange s 0 (len s - 1)

theorem prefix_length (s : List Int) : len (init s) = max 0 (len s - 1) := by
  simp only [init, len, subrange, Int.toNat_zero, List.drop_zero, Nat.sub_zero, List.length_take]
  omega

theorem prefix_update (s : List Int) (i v : Int) :
    subrange (update s i v) 0 (len s - 1) = update (init s) i v := by
  unfold init subrange update
  split <;> simp [List.take_set]

theorem prefix_read (s : List Int) (i : Int) :
    get (init s) i = if 0 ≤ i ∧ i < len (init s) then get s i else 0 := by
  split
  next h =>
    have hlen := prefix_length s
    unfold init
    rw [get_subrange _ (Int.le_refl _) h.1 (by omega), Int.zero_add]
  next h =>
    by_cases neg : i < 0
    · exact get_of_neg _ neg
    · exact get_of_len_le _ (by omega)

theorem update_eq (s : List Int) (i v : Int) :
    update s i v = s ↔ i < 0 ∨ len s ≤ i ∨ get s i = v := by
  constructor
  · intro h
    by_cases negative : i < 0
    · exact Or.inl negative
    by_cases past : len s ≤ i
    · exact Or.inr (Or.inl past)
    exact Or.inr (Or.inr (h ▸ get_update_hit s v (by omega) (by omega)))
  · rintro (neg | past | old)
    · simp [update, show ¬0 ≤ i by omega]
    · unfold update
      split
      · apply List.set_eq_of_length_le
        unfold len at past
        omega
      · rfl
    · apply ext (len_update s i v)
      intro j _ _
      rw [get_update]
      split
      next h => rw [← h.1, old]
      · rfl

theorem interval_descent (left right left' right' : Int)
    (nonnegative : left ≤ right) (smaller : right' - left' < right - left) :
    ((right' - left') + 1).toNat < ((right - left) + 1).toNat :=
  Makoto.Termination.embedLast ⟨by omega, smaller⟩

theorem positive_quotient_descent (m d : Int) (positive : 0 < m) (divisor : 2 ≤ d) :
    ((m / d) + 1).toNat < (m + 1).toNat := by
  apply Makoto.Termination.embedLast
  exact ⟨by omega, Int.ediv_lt_self_of_pos_of_ne_one positive (by omega)⟩

theorem prefix_descent (s : List Int) (nonempty : 0 < len s) :
    (len (init s) + 1).toNat < (len s + 1).toNat := by
  apply Makoto.Termination.embedLast
  rw [prefix_length]; omega

/-- A position-independent fold observes the same value on two equal slices,
including empty slices and slices at different offsets in different lists. The
step equations are required only inside the two established input domains. -/
theorem fold_equal_slices {α : Type} (fold : List Int → Int → Int → α)
    (seed : α) (step : α → Int → α) (left right : List Int) (a b : Int) (n : Nat)
    (empty : ∀ s ∈ [left, right], ∀ start, 0 ≤ start → start ≤ len s →
      fold s start start = seed)
    (next : ∀ s ∈ [left, right], ∀ start stop, 0 ≤ start → start ≤ stop → stop < len s →
      fold s start (stop + 1) = step (fold s start stop) (get s stop))
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (an : a + n ≤ len left) (bn : b + n ≤ len right)
    (bytes : ∀ j : Nat, j < n → get left (a + j) = get right (b + j)) :
    fold left a (a + n) = fold right b (b + n) := by
  induction n with
  | zero =>
    change fold left a (a + 0) = fold right b (b + 0)
    simp only [Int.add_zero]
    rw [empty left (by simp) a a0 (by omega), empty right (by simp) b b0 (by omega)]
  | succ n ih =>
    rw [show a + (n.succ : Int) = a + n + 1 by omega,
        show b + (n.succ : Int) = b + n + 1 by omega]
    rw [next left (by simp) a (a + n) a0 (by omega) (by omega),
        next right (by simp) b (b + n) b0 (by omega) (by omega)]
    rw [ih (by omega) (by omega) (fun j hj => bytes j (by omega)), bytes n (by omega)]

end NativeProof.Source
