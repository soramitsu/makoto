import CaptureRetail

/-!
The three unsigned remainder recipes in the measured receipt generator.
The reciprocal products are taken at full precision before UMULH reads
the top half. The multipliers satisfy 3k = 2^65 + 1 and 5k = 2^66 + 1
respectively. The quotient proofs use the bound x < 2^64 to show
the extra term cannot change either floor. The final multiply and
subtract use 64-bit arithmetic.
-/
namespace NiuePay.A64.Deferred.Capture.Generator
open NiuePay.Batch

def high (x k : Word) : Word := BitVec.ofNat 64 (x.toNat * k.toNat / 2^64)

private theorem scaled (x k : Word) (s : Nat) :
    (high x k >>> s).toNat = x.toNat * k.toNat / (2^64 * 2^s) := by
  have bound : x.toNat * k.toNat / 2^64 < 2^64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr
      (Nat.mul_lt_mul_of_lt_of_le x.isLt (Nat.le_of_lt k.isLt) (by decide))
  rw [BitVec.toNat_ushiftRight, high, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]

/-- UDIV followed by MSUB computes the remainder, including the
architectural zero-divisor result where UDIV returns zero. -/
theorem remVar (x y : Word) : x - (x / y) * y = x % y := by
  have product : ((x / y) * y).toNat = x.toNat / y.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt)]
  have below : (x / y) * y ≤ x :=
    BitVec.le_def.mpr (product.symm ▸ Nat.div_mul_le_self x.toNat y.toNat)
  rw [BitVec.toNat_eq, BitVec.toNat_sub_of_le below, product, BitVec.toNat_umod,
      Nat.mul_comm, Nat.sub_eq_of_eq_add (Nat.mod_add_div _ _).symm]

theorem rem3 (x : Word) :
    let q := high x 0xaaaaaaaaaaaaaaab >>> 1
    x - (q + (q <<< 1)) = x % 3 := by
  have quotient : high x 0xaaaaaaaaaaaaaaab >>> 1 = x / 3 := by
    rw [BitVec.toNat_eq, scaled, BitVec.toNat_udiv]
    change x.toNat * 0xaaaaaaaaaaaaaaab / (2^64 * 2) = x.toNat / 3
    omega
  dsimp only
  rw [quotient, BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_comm, ← BitVec.mul_succ]
  exact remVar x 3

theorem rem5 (x : Word) :
    let q := high x 0xcccccccccccccccd >>> 2
    x - (q + (q <<< 2)) = x % 5 := by
  have quotient : high x 0xcccccccccccccccd >>> 2 = x / 5 := by
    rw [BitVec.toNat_eq, scaled, BitVec.toNat_udiv]
    change x.toNat * 0xcccccccccccccccd / (2^64 * 4) = x.toNat / 5
    omega
  dsimp only
  rw [quotient, BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_comm, ← BitVec.mul_succ]
  exact remVar x 5

#print axioms remVar
#print axioms rem3
#print axioms rem5
end NiuePay.A64.Deferred.Capture.Generator
