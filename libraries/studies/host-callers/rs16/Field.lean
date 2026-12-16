import Std

/- The executable recurrence uses unsigned words. The reference polynomial
   operations use unbounded naturals with bit i the coefficient of X^i. -/
namespace Rs16Field

abbrev Word := BitVec 16

-- XOR the full shifted multiplicand for each set bit among the first n bits of b.
def carryless (a b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => carryless a b n ^^^ (if b.testBit n then a <<< n else 0)

-- A 16-bit multiplier has no further terms, even in unbounded arithmetic.
theorem carryless_complete (a : Nat) (b : Word) (n : Nat) :
    carryless a b.toNat (16 + n) = carryless a b.toNat 16 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have bound : b.toNat < 2 ^ (16 + n) :=
      Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.add_succ, carryless, ih, Nat.testBit_lt_two_pow bound]
    simp

-- Multiply a quotient polynomial by X^16 + X^12 + X^3 + X + 1.
def multiple (q : Nat) : Nat :=
  (q <<< 16) ^^^ (q <<< 12) ^^^ (q <<< 3) ^^^ (q <<< 1) ^^^ q

theorem modulus : multiple 1 = 0x1100b := rfl

-- The quotient is arbitrary. A Word remainder has degree strictly below 16.
def Remainder (p : Nat) (r : Word) : Prop :=
  ∃ q : Nat, p = r.toNat ^^^ multiple q

theorem Remainder.small (r : Word) : Remainder r.toNat r :=
  ⟨0, by rw [show multiple 0 = 0 by rfl, Nat.xor_zero]⟩

theorem multiple_xor (a b : Nat) : multiple (a ^^^ b) = multiple a ^^^ multiple b := by
  simp only [multiple, Nat.shiftLeft_xor_distrib]
  ac_rfl

theorem multiple_shift (q : Nat) : multiple (q <<< 1) = multiple q <<< 1 := by
  simp only [multiple, Nat.shiftLeft_xor_distrib, ← Nat.shiftLeft_add]

-- The leading coefficient cannot be cancelled by any lower-degree term.
theorem multiple_high {q : Nat} (h : q ≠ 0) :
    (multiple q).testBit (q.log2 + 16) = true := by
  have upper (i : Nat) (hi : q.log2 < i) : q.testBit i = false :=
    Nat.testBit_lt_two_pow ((Nat.log2_lt h).mp hi)
  simp only [multiple, Nat.testBit_xor, Nat.testBit_shiftLeft]
  simp (disch := omega) [Nat.testBit_log2 h, upper]

theorem Remainder.xor {p t : Nat} {r s : Word}
    (hr : Remainder p r) (hs : Remainder t s) : Remainder (p ^^^ t) (r ^^^ s) := by
  obtain ⟨q, rfl⟩ := hr
  obtain ⟨v, rfl⟩ := hs
  refine ⟨q ^^^ v, ?_⟩
  rw [multiple_xor, BitVec.toNat_xor]
  ac_rfl

-- Two remainders would differ by a multiple of the modulus that fits in
-- 16 bits. Only the zero polynomial has both properties.
theorem Remainder.unique {p : Nat} {r s : Word}
    (hr : Remainder p r) (hs : Remainder p s) : r = s := by
  obtain ⟨q, eq⟩ := hr.xor hs
  rw [Nat.xor_self] at eq
  by_cases h : q = 0
  · rw [h, show multiple 0 = 0 by rfl, Nat.xor_zero] at eq
    exact BitVec.xor_eq_zero_iff.mp (BitVec.eq_of_toNat_eq eq.symm)
  · have low : (r ^^^ s).toNat < 2 ^ (q.log2 + 16) :=
      Nat.lt_of_lt_of_le (r ^^^ s).isLt (Nat.pow_le_pow_right (by decide) (by omega))
    have high := congrArg (fun v => v.testBit (q.log2 + 16)) eq
    simp only [Nat.zero_testBit, Nat.testBit_xor, Nat.testBit_lt_two_pow low, multiple_high h] at high
    exact False.elim (Bool.false_ne_true high)

-- The checked multiply by two from rs16::times_x, including the 32-bit temporary.
def timesX (x : Word) : Word :=
  let t := 2 * x.zeroExtend 32
  if t ≥ 65536 then (t - 65536).truncate 16 ^^^ 0x100b else t.truncate 16

private theorem leading_bit {r : Nat} (hr : r < 2^16) :
    (r ^^^ 2^16) = r + 2^16 := by
  have eq := Nat.mod_add_div (r ^^^ 2^16) (2^16)
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr] at eq
  simpa using eq.symm

theorem timesX_reduces (x : Word) : Remainder (x.toNat <<< 1) (timesX x) := by
  let t := 2 * x.zeroExtend 32
  have twice : t.toNat = x.toNat <<< 1 := by
    have bound : 2 * x.toNat < 2^32 := by
      have := x.isLt
      omega
    unfold t
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by decide),
      show (2 : BitVec 32).toNat = 2 by rfl, Nat.mod_eq_of_lt bound, Nat.shiftLeft_eq, Nat.mul_comm]
  have bound : t.toNat < 2 * 2^16 := by
    rw [twice, Nat.shiftLeft_eq]
    have := x.isLt
    omega
  rw [← twice]
  change Remainder t.toNat
    (if t ≥ 65536 then (t - 65536).truncate 16 ^^^ 0x100b else t.truncate 16)
  split
  next h =>
    refine ⟨1, ?_⟩
    have hi : 2^16 ≤ t.toNat := h
    have lo : t.toNat - 2^16 < 2^16 := by omega
    rw [BitVec.toNat_xor, BitVec.toNat_setWidth, BitVec.toNat_sub_of_le h,
      show (65536 : BitVec 32).toNat = 2^16 by rfl, Nat.mod_eq_of_lt lo, Nat.xor_assoc,
      modulus, show (0x100b : Word).toNat ^^^ 0x1100b = 2^16 by rfl, leading_bit lo]
    omega
  next h =>
    refine ⟨0, ?_⟩
    have lo : t.toNat < 2^16 := Nat.lt_of_not_ge h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt lo, show multiple 0 = 0 by rfl, Nat.xor_zero]

theorem Remainder.shift {p : Nat} {r : Word}
    (h : Remainder p r) : Remainder (p <<< 1) (timesX r) := by
  obtain ⟨q, rfl⟩ := h
  obtain ⟨v, hv⟩ := timesX_reduces r
  refine ⟨v ^^^ (q <<< 1), ?_⟩
  rw [Nat.shiftLeft_xor_distrib, hv, multiple_xor, multiple_shift, Nat.xor_assoc]

structure State where
  sum : Word
  term : Word
  bits : Word

-- The three components of the multiply contract in rs16.spec.mkt.
def multiply (a b : Word) : Nat → State
  | 0 => ⟨0, a, b⟩
  | n + 1 =>
    let p := multiply a b n
    let sum := if (p.bits &&& 1) ≠ 0 then p.sum ^^^ p.term else p.sum
    ⟨sum &&& 65535, timesX p.term &&& 65535, p.bits >>> 1⟩

theorem mask (x : Word) : x &&& 65535 = x := BitVec.and_allOnes

theorem bit (b : Word) (n : Nat) :
    ((b >>> n) &&& 1) ≠ 0 ↔ b.toNat.testBit n = true := by
  rw [Ne, BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    show (1 : Word).toNat = 1 by rfl, show (0 : Word).toNat = 0 by rfl, Nat.and_one_is_mod]
  have h := Nat.testBit_shiftRight (i := n) (j := 0) b.toNat
  rw [Nat.add_zero, Nat.testBit_zero] at h
  rw [← h, decide_eq_true_eq]
  omega

-- The current term represents a times X^n. When bit n is set, add this
-- term to the partial product, then advance to the next power of X.
theorem prefix_correct (a b : Word) (n : Nat) :
    Remainder (carryless a.toNat b.toNat n) (multiply a b n).sum ∧
    Remainder (a.toNat <<< n) (multiply a b n).term ∧
    (multiply a b n).bits = b >>> n := by
  induction n with
  | zero =>
    simp only [multiply, carryless, Nat.shiftLeft_zero, BitVec.ushiftRight_zero]
    exact ⟨Remainder.small 0, Remainder.small a, trivial⟩
  | succ n ih =>
    obtain ⟨sum, term, bits⟩ := ih
    simp only [multiply, carryless, mask, bits, bit, Nat.shiftLeft_add, BitVec.shiftRight_add]
    refine ⟨?_, term.shift, trivial⟩
    split
    · exact sum.xor term
    · simpa using sum

theorem product_correct (a b r : Word) :
    Remainder (carryless a.toNat b.toNat 16) r ↔ r = (multiply a b 16).sum := by
  have ok := (prefix_correct a b 16).1
  exact ⟨fun h => h.unique ok, fun h => h.symm ▸ ok⟩

end Rs16Field
