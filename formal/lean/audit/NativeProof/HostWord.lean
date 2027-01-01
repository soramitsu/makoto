import audit.NativeProof.HostBitsSource
import audit.NativeProof.RuntimeBitsSource
import audit.NativeProof.AxiomCheck

/-! The word operations of the production interpreter in `toolchain/interp`
have the results of the word model for every pair of u64 or usize values.
`RuntimeWordSource` and `RuntimeBitsSource` were first extracted from the
Rust interpreter of revision 48cecfbf. The proofs about the arithmetic
checker use their definitions, which these theorems connect to the code that
runs now. -/
namespace NativeProof.HostWord
open RuntimeWord (Op Relation)

/-- The value of a word without a sign, as the model stores it. -/
def value (r : Option Stored) : Option Int := r.map small

/-- A natural number below 2^64 is stored as one word without a sign. -/
theorem stored (n : Nat) (fits : n < 2^64) : integer (n : Int) = .word false n := by
  have low : (n : Int) ≥ 0 := by omega
  have high : (n : Int) ≤ 18446744073709551615 := by omega
  unfold integer
  rw [if_pos low, if_pos high, Int.toNat_natCast]

theorem value_fit (z : Int) : value (fit (integer z)) = if 0 ≤ z ∧ z < 2^64 then some z else none := by
  by_cases inside : 0 ≤ z ∧ z < 2^64
  · rw [if_pos inside]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le inside.1
    rw [stored n (by omega)]
    rfl
  · rw [if_neg inside]
    unfold integer
    split
    · rw [if_neg (by omega)]
      have upper : ¬ z.toNat / 2^64 = 0 := by omega
      unfold fromMagnitude
      simp only [upper, if_false, Bool.false_eq_true, false_and]
      rfl
    · split
      · rfl
      · have upper : ¬ (-z).toNat / 2^64 = 0 := by omega
        unfold fromMagnitude
        simp only [upper, if_false]
        split <;> rfl

theorem value_product (m : Nat) (fits : m < 2^128) :
    value (fit (fromMagnitude false (m % 2^128))) = if m < 2^64 then some (m : Int) else none := by
  rw [Nat.mod_eq_of_lt fits]
  by_cases one : m < 2^64
  · have upper : m / 2^64 = 0 := Nat.div_eq_of_lt one
    have low : m % 2^64 = m := Nat.mod_eq_of_lt one
    simp [fromMagnitude, upper, low, one, fit, contains, value, small]
  · have upper : ¬ m / 2^64 = 0 := by omega
    simp [fromMagnitude, upper, one, fit, contains, value]

/-- Addition, subtraction and multiplication with their overflow faults. -/
theorem arithmetic (op : Op) (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    value (arith op a b) = RuntimeWord.execute op a b := by
  cases op with
  | add =>
    simp only [arith, add, value_fit, small, Bool.false_eq_true, if_false, RuntimeWord.execute]
    repeat' split
    all_goals first | rfl | (exfalso; omega)
  | sub =>
    simp only [arith, subtract, value_fit, small, Bool.false_eq_true, if_false, RuntimeWord.execute]
    repeat' split
    all_goals first | rfl | (exfalso; omega)
  | mul =>
    have product : a * b < 2^128 := by
      have h := Nat.mul_lt_mul'' ha hb
      have : (2:Nat)^64 * 2^64 = 2^128 := by decide
      omega
    simp only [arith, multiply]
    rw [value_product _ product]
    simp only [RuntimeWord.execute]
    have cast : (a : Int) * b = ((a * b : Nat) : Int) := by simp
    rw [cast]
    generalize a * b = m at product
    repeat' split
    all_goals first | rfl | (exfalso; omega)

/-- The four comparisons of two words. -/
theorem comparisons (op : Relation) (a b : Nat) :
    compared op (compareInt a b) = RuntimeWord.ordered op a b := by
  unfold compareInt
  cases op <;> simp only [compared, RuntimeWord.ordered] <;> repeat' split
  all_goals (first | (simp; omega) | (simp_all; done) | (simp_all; omega))

theorem equality (neg same : Bool) : equalValue neg same = RuntimeWord.equalValue neg same := by
  cases neg <;> cases same <;> rfl

theorem division (a b : Nat) (ha : a < 2^64) :
    value (divide (.word false a) (.word false b)) = RuntimeBits.divide a b := by
  have quotient : Int.tdiv (a : Int) b = ((a / b : Nat) : Int) := by simp
  have bound : a / b < 2^64 := Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha
  unfold divide RuntimeBits.divide
  simp only [small, Bool.false_eq_true, if_false, quotient, stored _ bound]
  split <;> rfl

theorem shifting (a b : Nat) (ha : a < 2^64) :
    value (shift (.word false a) b) = RuntimeBits.shift a b := by
  have shifted : (a : Int) >>> b = ((a >>> b : Nat) : Int) := by simp
  have bound : a >>> b < 2^64 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
  unfold shift RuntimeBits.shift
  by_cases wide : b ≥ 64
  · have h : (b : Int) < 0 ∨ (b : Int) ≥ 64 := by omega
    rw [if_pos wide, if_pos h]
    rfl
  · have h : ¬ ((b : Int) < 0 ∨ (b : Int) ≥ 64) := by omega
    have count : ¬ b > 127 := by omega
    rw [if_neg wide, if_neg h, if_neg count]
    simp only [small, Bool.false_eq_true, if_false, Int.toNat_natCast, shifted, stored _ bound]
    rfl

private theorem word_bits (a : Nat) (fits : a < 2^64) : RuntimeBits.bits a = a := by
  unfold RuntimeBits.bits
  have h : ((a : Int) % (2^128 : Int)).toNat = a := by omega
  rw [h, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt fits]

private theorem from_bits (x : Nat) (fits : x < 2^64) : RuntimeBits.fromBits x = (x : Int) := by
  unfold RuntimeBits.fromBits
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt fits]
  have h : x < 2^127 := by omega
  simp only [h, if_true]
  omega

theorem masking (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    small (mask (.word false a) (.word false b)) = RuntimeBits.mask a b := by
  have both : a &&& b < 2^64 := Nat.lt_of_le_of_lt Nat.and_le_left ha
  unfold RuntimeBits.mask
  rw [word_bits a ha, word_bits b hb, from_bits _ both]
  simp only [mask, fromBits, lowBits, small, Bool.false_eq_true, if_false, Nat.mod_eq_of_lt both]

/-- A cast between u64 and usize keeps the word. -/
theorem wrapping (a : Nat) (ha : a < 2^64) :
    small (wrap (.word false a)) = RuntimeBits.fromBits (RuntimeBits.bits a) := by
  rw [word_bits a ha, from_bits a ha]
  simp only [wrap, fromBits, lowBits, small, Bool.false_eq_true, if_false, Nat.mod_eq_of_lt ha]

/-- Both wrong operators are visible in the results. -/
theorem wrong_operators :
    value (wrongAdd (.word false 5) (.word false 3)) = some 2 ∧
    value (add (.word false 5) (.word false 3)) = some 8 ∧
    value (wrongShift (.word false 8) 1) = some 16 ∧
    value (shift (.word false 8) 1) = some 4 := by decide

run_cmd do
  checkNativeProofAxioms ``arithmetic
  checkNativeProofAxioms ``comparisons
  checkNativeProofAxioms ``equality
  checkNativeProofAxioms ``division
  checkNativeProofAxioms ``shifting
  checkNativeProofAxioms ``masking
  checkNativeProofAxioms ``wrapping
  checkNativeProofAxioms ``wrong_operators

end NativeProof.HostWord
