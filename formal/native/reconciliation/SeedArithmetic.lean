import CaptureRetail

/-!
The low half of each product uses modular multiplication. Multiplying
by the divisor recovers the draw. Only the low interval of the product
can multiply back without wrapping. Rotation folds the parity test into
the unsigned comparison for multiples of ten.
-/
namespace NiuePay.A64.Deferred.Capture.Generator
open NiuePay.Batch

private theorem divides (x inv d bound : Word) (pos : 0 < d.toNat) (unit : inv * d = 1#64)
    (limit : bound.toNat = (2^64-1) / d.toNat) :
    x * inv ≤ bound ↔ x % d = 0 := by
  rw [BitVec.le_def, limit, BitVec.toNat_eq, BitVec.toNat_umod]
  change (x*inv).toNat ≤ _ ↔ x.toNat % d.toNat = 0
  constructor
  · intro small
    have fit := (Nat.le_div_iff_mul_le pos).mp small
    have back : x * inv * d = x := by rw [BitVec.mul_assoc, unit, BitVec.mul_one]
    have eq := congrArg BitVec.toNat back
    rw [BitVec.toNat_mul_of_lt (Nat.lt_of_le_of_lt fit (by decide))] at eq
    rw [← eq, Nat.mul_mod_left]
  · intro exactDiv
    have eq := Nat.mod_add_div' x.toNat d.toNat
    rw [exactDiv, Nat.zero_add] at eq
    have factors : x / d * d = x := by
      rw [BitVec.toNat_eq, BitVec.toNat_mul, BitVec.toNat_udiv, eq, Nat.mod_eq_of_lt x.isLt]
    have product : x * inv = x / d := by
      calc
        x * inv = (x / d * d) * inv := congrArg (· * inv) factors.symm
        _ = x / d := by rw [BitVec.mul_assoc, BitVec.mul_comm d inv, unit, BitVec.mul_one]
    rw [product, BitVec.toNat_udiv]
    exact Nat.div_le_div_right (Nat.le_sub_one_of_lt x.isLt)

private theorem rotated (y : Word) :
    y.rotateRight 1 ≤ 0x1999999999999999 ↔
      y ≤ 0x3333333333333333 ∧ y.toNat % 2 = 0 := by
  rw [BitVec.le_def, BitVec.toNat_rotateRight, BitVec.le_def,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  change y.toNat / 2 ||| ((y.toNat * 2^63) % (2 * 2^63)) ≤ 1844674407370955161 ↔
    y.toNat ≤ 3689348814741910323 ∧ y.toNat % 2 = 0
  rw [Nat.mul_mod_mul_right]
  by_cases h : y.toNat % 2 = 0
  · rw [h, Nat.zero_mul, Nat.or_zero]
    omega
  · rw [show y.toNat % 2 = 1 by omega, Nat.one_mul]
    have : 2^63 ≤ y.toNat / 2 ||| 2^63 := Nat.right_le_or
    omega

theorem div3 (x : Word) : x * 0xaaaaaaaaaaaaaaab ≤ 0x5555555555555555 ↔ x % 3 = 0 :=
  divides _ _ _ _ (by decide) (by decide) (by decide)

theorem div5 (x : Word) : x * 0xcccccccccccccccd ≤ 0x3333333333333333 ↔ x % 5 = 0 :=
  divides _ _ _ _ (by decide) (by decide) (by decide)

theorem div10 (x : Word) :
    (x * 0xcccccccccccccccd).rotateRight 1 ≤ 0x1999999999999999 ↔ x % 10 = 0 := by
  have parity : (x * 0xcccccccccccccccd).toNat % 2 = x.toNat % 2 := by
    rw [BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.mul_mod]
    change (x.toNat % 2 * 1) % 2 = x.toNat % 2
    rw [Nat.mul_one, Nat.mod_mod]
  rw [rotated, div5, parity, BitVec.toNat_eq, BitVec.toNat_eq,
    BitVec.toNat_umod, BitVec.toNat_umod]
  change x.toNat % 5 = 0 ∧ x.toNat % 2 = 0 ↔ x.toNat % 10 = 0
  omega

#print axioms div3
#print axioms div5
#print axioms div10
end NiuePay.A64.Deferred.Capture.Generator
