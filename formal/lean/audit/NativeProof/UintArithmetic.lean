import Std

/-!
Word equations of std/uint/src/uint.spec.mkt, interpreted as whole numbers.
This is an independent transcription. The public lemmas in uint.proof.mkt state
the same facts, and native replay checks them without invoking Lean.

The radix is 2^64 for partial products, 2^128 for words and 2^256 for values.
Subtraction uses Int so that negative intermediate results retain their sign.
-/

namespace UintArithmetic

local notation "R" => (18446744073709551616 : Nat)
local notation "B" => (340282366920938463463374607431768211456 : Nat)

def lo (a : Nat) := a % R
def hi (a : Nat) := (a / R) % R

def cross_lo_hi (a b : Nat) := lo a * hi b + hi (lo a * lo b)
def cross_hi_lo (a b : Nat) := hi a * lo b + lo (cross_lo_hi a b)

def product_hi (a b : Nat) := hi a * hi b + hi (cross_lo_hi a b) + hi (cross_hi_lo a b)
def product_lo (a b : Nat) := lo (cross_hi_lo a b) * R + lo (lo a * lo b)

private theorem split (a : Nat) (ha : a < B) : hi a * R + lo a = a := by
  unfold hi lo
  omega

private theorem lo_bound (a : Nat) : lo a ≤ 18446744073709551615 := by
  unfold lo
  omega

private theorem hi_bound (a : Nat) : hi a ≤ 18446744073709551615 := by
  unfold hi
  omega

private theorem fits (x y z : Nat) (hx : x ≤ 18446744073709551615)
    (hy : y ≤ 18446744073709551615) (hz : z ≤ 18446744073709551615) :
    x * y + z < B := by
  have := Nat.mul_le_mul hx hy
  omega

private theorem recombine (p q s t h₀ l₀ h₁ l₁ h₂ l₂ : Nat)
    (e₀ : h₀ * R + l₀ = p) (e₁ : h₁ * R + l₁ = q + h₀) (e₂ : h₂ * R + l₂ = s + l₁) :
    (t + h₁ + h₂) * B + (l₂ * R + l₀) = t * B + q * R + s * R + p := by
  grind

theorem widening_mul (a b : Nat) (ha : a < B) (hb : b < B) :
    product_hi a b * B + product_lo a b = a * b := by
  have h00 := split _ (show lo a * lo b < B from by
    have := Nat.mul_le_mul (lo_bound a) (lo_bound b)
    omega)
  have h01 := split (cross_lo_hi a b) (fits _ _ _ (lo_bound a) (hi_bound b) (hi_bound _))
  have h10 := split (cross_hi_lo a b) (fits _ _ _ (hi_bound a) (lo_bound b) (lo_bound _))
  have expand : a * b = hi a * hi b * B + lo a * hi b * R
      + hi a * lo b * R + lo a * lo b := by
    calc
      _ = (hi a * R + lo a) * (hi b * R + lo b) := by rw [split a ha, split b hb]
      _ = _ := by grind
  rw [expand]
  exact recombine _ _ _ _ _ _ _ _ _ _ h00 h01 h10

structure U256 where
  hi : Fin B
  lo : Fin B

def value (a : U256) := a.hi.val * B + a.lo.val

-- Largest word and the modulus 2^256.
local notation "M" => (340282366920938463463374607431768211455 : Nat)
local notation "D" => (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Nat)

def sum_mod (x : Nat) := if x > M then x - M - 1 else x

def sum_hi (a b : U256) :=
  a.hi.val + b.hi.val + (if a.lo.val + b.lo.val > M then 1 else 0)

theorem overflowing_add (a b : U256) :
    sum_mod (sum_hi a b) * B + sum_mod (a.lo.val + b.lo.val) = (value a + value b) % D ∧
    (sum_hi a b > M ↔ value a + value b ≥ D) := by
  unfold sum_mod sum_hi value
  split <;> split <;> omega

def diff_mod (x : Int) := if x < 0 then x + M + 1 else x

def diff_hi (a b : U256) : Int :=
  (a.hi.val : Int) - b.hi.val - (if a.lo.val < b.lo.val then 1 else 0)

theorem overflowing_sub (a b : U256) :
    diff_mod (diff_hi a b) * B + diff_mod ((a.lo.val : Int) - b.lo.val) =
      ((value a : Int) - value b) % D ∧
    (diff_hi a b < 0 ↔ value a < value b) := by
  unfold diff_mod diff_hi value
  split <;> split <;> omega

def partial_sum (a b : U256) := product_hi a.lo b.lo + product_lo a.hi b.lo
def final_sum (a b : U256) := sum_mod (partial_sum a b) + product_lo a.lo b.hi
def upper_word (a b : U256) := sum_mod (final_sum a b)
def product_overflows (a b : U256) : Prop :=
  (a.hi.val ≠ 0 ∧ b.hi.val ≠ 0) ∨ product_hi a.hi b.lo ≠ 0 ∨ product_hi a.lo b.hi ≠ 0 ∨
  partial_sum a b > M ∨ final_sum a b > M

private theorem product_hi_bound (a b : Nat) : product_hi a b < B := by
  have := Nat.mul_le_mul (hi_bound a) (hi_bound b)
  have := hi_bound (cross_lo_hi a b)
  have := hi_bound (cross_hi_lo a b)
  unfold product_hi
  omega

private theorem product_lo_bound (a b : Nat) : product_lo a b < B := by
  have := lo_bound (cross_hi_lo a b)
  have := lo_bound (lo a * lo b)
  unfold product_lo
  omega

private def carry (n : Nat) := if n > M then 1 else 0

private theorem sum_bound (x y : Nat) (hx : x < B) (hy : y < B) : sum_mod (x + y) < B := by
  unfold sum_mod
  split <;> omega

private theorem sum_split (n : Nat) : carry n * B + sum_mod n = n := by
  unfold carry sum_mod
  split <;> omega

-- The discarded coefficient of 2^256 is a sum of five nonnegative terms.
-- It is nonzero precisely when at least one overflow condition holds.
private theorem combine_words (a b c d h₀ l₀ h₁ l₁ h₂ l₂ c₁ p c₂ u : Nat)
    (e₀ : h₀ * B + l₀ = b * d)
    (e₁ : h₁ * B + l₁ = a * d)
    (e₂ : h₂ * B + l₂ = b * c)
    (s₁ : c₁ * B + p = h₀ + l₁)
    (s₂ : c₂ * B + u = p + l₂) :
    (a * B + b) * (c * B + d) = u * B + l₀ + (a * c + h₁ + h₂ + c₁ + c₂) * D := by
  grind

private theorem decode (x q r : Nat) (hr : r < D) (eq : x = r + q * D) :
    r = x % D ∧ (q ≠ 0 ↔ x ≥ D) := by
  rw [eq]
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · omega

theorem overflowing_mul (a b : U256) :
    upper_word a b * B + product_lo a.lo b.lo = value a * value b % D ∧
    (product_overflows a b ↔ value a * value b ≥ D) := by
  have part : sum_mod (partial_sum a b) < B :=
    sum_bound _ _ (product_hi_bound _ _) (product_lo_bound _ _)
  have top : upper_word a b < B := sum_bound _ _ part (product_lo_bound _ _)
  have output : upper_word a b * B + product_lo a.lo b.lo < D := by
    have := product_lo_bound a.lo b.lo
    omega
  have eq := combine_words a.hi a.lo b.hi b.lo _ _ _ _ _ _ _ _ _ _
    (widening_mul _ _ a.lo.isLt b.lo.isLt)
    (widening_mul _ _ a.hi.isLt b.lo.isLt)
    (widening_mul _ _ a.lo.isLt b.hi.isLt)
    (sum_split (partial_sum a b)) (sum_split (final_sum a b))
  obtain ⟨low,flag⟩ := decode (value a * value b) _ _ output eq
  refine ⟨low, ?_⟩
  rw [← flag]
  simp [product_overflows, Nat.add_eq_zero_iff, Nat.mul_eq_zero, carry]
  clear part top output eq low flag
  grind only

-- The division contracts state integer quotients and remainders directly.
-- checked_div_u128 rejects by comparing words, which is exact.
theorem rejected (hi lo d : Nat) (hl : lo < B) :
    hi ≥ d ↔ d = 0 ∨ (hi * B + lo) / d ≥ B := by
  by_cases hd : d = 0
  · simp [hd]
  · rw [or_iff_right hd, ge_iff_le, ge_iff_le, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd), Nat.mul_comm B d]
    omega

end UintArithmetic
