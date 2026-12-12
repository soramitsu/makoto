/- Arithmetic facts used by the version 4 product and wide-literal preparation.
The caller supplies the bounds obtained from the original hypotheses, and the
quotient and remainder computed by the translator. These lemmas concern the
integer interpretation, independently of the Rust traversal and wire decoder. -/
import Std

namespace NativeProof.WideProducts

/-- Replacing a literal by q·K + r preserves its value, including for negative
literals, when the chosen quotient and remainder reconstruct the literal. -/
theorem split_literal (n q r k : Int) (low : 2^120 ≤ k) (high : k ≤ 2^120)
    (split : n = q * 2^120 + r) : q * k + r = n := by
  rw [Int.le_antisymm high low, ← split]

/-- The constant product case for two widened 64-bit unsigned operands. -/
theorem widened_product (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ux : x ≤ 2^64 - 1) (uy : y ≤ 2^64 - 1) :
    0 ≤ x * y ∧ x * y ≤ 2^128 - 1 := by
  refine ⟨Int.mul_nonneg hx hy, ?_⟩
  have first := Int.mul_le_mul_of_nonneg_right ux hy
  have second := Int.mul_le_mul_of_nonneg_left uy (show (0 : Int) ≤ 2^64 - 1 by decide)
  omega

/-- Assigning the fresh product binder its mathematical value satisfies all
four planes emitted in products.rs. The bounds may straddle zero. -/
theorem planes (x y a b c d : Int)
    (ax : a ≤ x) (xb : x ≤ b) (cy : c ≤ y) (yd : y ≤ d) :
    a*y + c*x - a*c ≤ x*y ∧ b*y + d*x - b*d ≤ x*y ∧
    x*y ≤ b*y + c*x - b*c ∧ x*y ≤ a*y + d*x - a*d := by
  have ac := Int.mul_nonneg (Int.sub_nonneg.mpr ax) (Int.sub_nonneg.mpr cy)
  have bd := Int.mul_nonneg (Int.sub_nonneg.mpr xb) (Int.sub_nonneg.mpr yd)
  have bc := Int.mul_nonneg (Int.sub_nonneg.mpr xb) (Int.sub_nonneg.mpr cy)
  have ad := Int.mul_nonneg (Int.sub_nonneg.mpr ax) (Int.sub_nonneg.mpr yd)
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm x c, Int.mul_comm x d] at ac bd bc ad
  omega

private theorem segment (x y a b lo hi : Int) (ax : a ≤ x) (xb : x ≤ b)
    (left : lo ≤ a*y ∧ a*y ≤ hi) (right : lo ≤ b*y ∧ b*y ≤ hi) :
    lo ≤ x*y ∧ x*y ≤ hi := by
  by_cases h : 0 ≤ y
  · exact ⟨Int.le_trans left.1 (Int.mul_le_mul_of_nonneg_right ax h),
           Int.le_trans (Int.mul_le_mul_of_nonneg_right xb h) right.2⟩
  · have neg : 0 ≤ -y := by omega
    have l := Int.mul_le_mul_of_nonneg_right ax neg
    have r := Int.mul_le_mul_of_nonneg_right xb neg
    simp only [Int.mul_neg] at l r
    omega

/-- Any interval enclosing the four corner products encloses x·y. -/
theorem corners (x y a b c d lo hi : Int)
    (ax : a ≤ x) (xb : x ≤ b) (cy : c ≤ y) (yd : y ≤ d)
    (ac : lo ≤ a*c ∧ a*c ≤ hi) (ad : lo ≤ a*d ∧ a*d ≤ hi)
    (bc : lo ≤ b*c ∧ b*c ≤ hi) (bd : lo ≤ b*d ∧ b*d ≤ hi) :
    lo ≤ x*y ∧ x*y ≤ hi := by
  apply segment x y a b lo hi ax xb
  · rw [Int.mul_comm a y]
    exact segment y a c d lo hi cy yd (by rwa [Int.mul_comm c a]) (by rwa [Int.mul_comm d a])
  · rw [Int.mul_comm b y]
    exact segment y b c d lo hi cy yd (by rwa [Int.mul_comm c b]) (by rwa [Int.mul_comm d b])

end NativeProof.WideProducts
