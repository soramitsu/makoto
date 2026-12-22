import Makoto.Prelude
import audit.NativeProof.AxiomCheck

/-! Arithmetic behind `makoto-linear/4-big-integers/1` (A3 §5). The Rust preparation adds
these facts under fresh names. The verifier must still regenerate the prepared goal. -/
namespace NativeProof.BigIntegers

/-! ## Quotients. A remainder is `n - d * q` for every divisor, zero included. -/

theorem euclid_remainder (n d : Int) : n % d = n - d * (n / d) := Int.emod_def n d

theorem truncated_remainder (n d : Int) : n.tmod d = n - d * n.tdiv d := Int.tmod_def n d

theorem euclid_bounds (n s : Int) (pos : 0 < s) :
    0 ≤ n - s * (n / s) ∧ n - s * (n / s) < s := by
  rw [← Int.emod_def]
  exact ⟨Int.emod_nonneg n (Int.ne_of_gt pos), Int.emod_lt_of_pos n pos⟩

theorem euclid_quotient (n s : Int) (pos : 0 < s) (sign : 0 ≤ n) : 0 ≤ n / s ∧ n / s ≤ n :=
  ⟨Int.ediv_nonneg sign (Int.le_of_lt pos), Int.ediv_le_self s sign⟩

theorem truncated_bounds (n s : Int) (pos : 0 < s) :
    (0 ≤ n ∧ 0 ≤ n.tdiv s ∧ 0 ≤ n - s * n.tdiv s ∧ n - s * n.tdiv s < s) ∨
    (n ≤ 0 ∧ n.tdiv s ≤ 0 ∧ 0 - s < n - s * n.tdiv s ∧ n - s * n.tdiv s ≤ 0) := by
  rcases Int.le_total 0 n with sign | sign
  · left
    rw [Int.tdiv_eq_ediv_of_nonneg sign]
    exact ⟨sign, (euclid_quotient n s pos sign).1, euclid_bounds n s pos⟩
  · right
    have flip : 0 ≤ -n := by omega
    have quotient : n.tdiv s = -((-n) / s) := by
      rw [← Int.tdiv_eq_ediv_of_nonneg flip, Int.neg_tdiv, Int.neg_neg]
    have bounds := euclid_bounds (-n) s pos
    have nonneg := (euclid_quotient (-n) s pos flip).1
    rw [quotient, Int.mul_neg]
    omega

theorem truncated_nonnegative (n s : Int) (pos : 0 < s) (sign : 0 ≤ n) :
    (0 ≤ n.tdiv s ∧ n.tdiv s ≤ n) ∧ 0 ≤ n - s * n.tdiv s ∧ n - s * n.tdiv s < s := by
  rw [Int.tdiv_eq_ediv_of_nonneg sign]
  exact ⟨euclid_quotient n s pos sign, euclid_bounds n s pos⟩

/-- The three cases of a divisor of unknown sign. -/
theorem zero_divisor (n : Int) : n / 0 = 0 ∧ n.tdiv 0 = 0 :=
  ⟨Int.ediv_zero n, Int.tdiv_zero n⟩

theorem negative_divisor (n s : Int) :
    n / (-s) = -(n / s) ∧ n % (-s) = n % s ∧
    n.tdiv (-s) = -(n.tdiv s) ∧ n.tmod (-s) = n.tmod s :=
  ⟨Int.ediv_neg n s, Int.emod_neg n s, Int.tdiv_neg n s, Int.tmod_neg n s⟩

/-! ## Powers of two -/

theorem power_positive (k : Int) : 1 ≤ Makoto.pow2 k := by
  have : 0 < (2 : Int) ^ k.toNat := Int.pow_pos (by decide)
  unfold Makoto.pow2
  omega

theorem power_two (k : Int) (pos : 0 < k) : 2 ≤ Makoto.pow2 k := by
  obtain ⟨m, eq⟩ : ∃ m, k.toNat = m + 1 := ⟨k.toNat - 1, by omega⟩
  have : 0 < (2 : Int) ^ m := Int.pow_pos (by decide)
  unfold Makoto.pow2
  rw [eq, Int.pow_succ]
  omega

theorem power_negative (k : Int) (neg : k ≤ 0) : Makoto.pow2 k = 1 := by
  unfold Makoto.pow2
  rw [Int.toNat_of_nonpos neg]
  rfl

/-! ## Products -/

theorem product_row (a b : Int) (first : 0 ≤ a) (second : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg first second

theorem square_row (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with sign | sign
  · exact Int.mul_nonneg sign sign
  · exact Int.mul_nonneg_of_nonpos_of_nonpos sign sign

theorem distribute (c : Prop) [Decidable c] (x a b : Int) :
    x * (if c then a else b) = if c then x * a else x * b := by
  split <;> rfl

private theorem corner (x y l u : Int) (low : l ≤ x) (high : x ≤ u) :
    min (l * y) (u * y) ≤ x * y ∧ x * y ≤ max (l * y) (u * y) := by
  rcases Int.le_total 0 y with sign | sign
  · have a := Int.mul_le_mul_of_nonneg_right low sign
    have b := Int.mul_le_mul_of_nonneg_right high sign
    omega
  · have a := Int.mul_le_mul_of_nonpos_right low sign
    have b := Int.mul_le_mul_of_nonpos_right high sign
    omega

theorem corners (x y l u l' u' : Int) (hx : l ≤ x ∧ x ≤ u) (hy : l' ≤ y ∧ y ≤ u') :
    min (min (l * l') (l * u')) (min (u * l') (u * u')) ≤ x * y ∧
    x * y ≤ max (max (l * l') (l * u')) (max (u * l') (u * u')) := by
  have outer := corner x y l u hx.1 hx.2
  have low := corner y l l' u' hy.1 hy.2
  have high := corner y u l' u' hy.1 hy.2
  simp only [Int.mul_comm y, Int.mul_comm l', Int.mul_comm u'] at low high
  omega

/-! ## Bitwise operations. Every signed width that holds both operands gives one result, so
the closed evaluator can use the operation on unbounded integers. -/

private theorem widen (n m : Nat) (x : Int) (le : n ≤ m)
    (low : -2 ^ (n - 1) ≤ x) (high : x < 2 ^ (n - 1)) (pos : 0 < n) :
    BitVec.ofInt m x = (BitVec.ofInt n x).signExtend m := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le le, BitVec.toInt_ofInt_eq_self pos low high]
  have grow : (2 : Int) ^ (n - 1) ≤ 2 ^ (m - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) (show n - 1 ≤ m - 1 by omega)
  exact BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)

theorem width_independent (n m : Nat) (x y : Int) (le : n ≤ m) (pos : 0 < n)
    (hx : -2 ^ (n - 1) ≤ x ∧ x < 2 ^ (n - 1)) (hy : -2 ^ (n - 1) ≤ y ∧ y < 2 ^ (n - 1)) :
    Makoto.band m true x y = Makoto.band n true x y ∧
    Makoto.bor m true x y = Makoto.bor n true x y ∧
    Makoto.bxor m true x y = Makoto.bxor n true x y := by
  simp only [Makoto.band, Makoto.bor, Makoto.bxor, Makoto.ofBits, if_true,
    widen n m x le hx.1 hx.2 pos, widen n m y le hy.1 hy.2 pos,
    ← BitVec.signExtend_and, ← BitVec.signExtend_or, ← BitVec.signExtend_xor,
    BitVec.toInt_signExtend_of_le le, and_self]

end NativeProof.BigIntegers

run_cmd
  for name in [`NativeProof.BigIntegers.euclid_remainder, `NativeProof.BigIntegers.truncated_remainder,
      `NativeProof.BigIntegers.euclid_bounds, `NativeProof.BigIntegers.euclid_quotient,
      `NativeProof.BigIntegers.truncated_bounds, `NativeProof.BigIntegers.truncated_nonnegative,
      `NativeProof.BigIntegers.zero_divisor, `NativeProof.BigIntegers.negative_divisor,
      `NativeProof.BigIntegers.power_positive, `NativeProof.BigIntegers.power_two,
      `NativeProof.BigIntegers.power_negative, `NativeProof.BigIntegers.product_row,
      `NativeProof.BigIntegers.square_row, `NativeProof.BigIntegers.distribute,
      `NativeProof.BigIntegers.corners, `NativeProof.BigIntegers.width_independent] do
    checkNativeProofAxioms name
