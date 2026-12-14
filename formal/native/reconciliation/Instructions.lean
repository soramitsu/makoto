import Spec

/-! Normal forms for tests in the lifted ARM64 decision tree. -/
namespace NiuePay.Batch

theorem shapeTest (x : Word) : (x >>> 16 = 0) ↔ x.toNat ≤ 65535 := by
  rw [BitVec.toNat_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change x.toNat / 65536 = 0 ↔ _
  omega

theorem fullTest (x : Word) : x + 1 = 0 ↔ x = top := by
  simp only [BitVec.toNat_eq, BitVec.toNat_add]
  change (x.toNat + 1) % (2 ^ 64) = 0 ↔ x.toNat = 18446744073709551615
  omega

theorem noCarry (x y : Word) : x ≤ ~~~y ↔ x.toNat + y.toNat < 2^64 := by
  rw [BitVec.le_def, BitVec.toNat_not]
  omega

-- The AND and TBZ operations see zero-extended bytes. Prove both mask
-- descriptions against the source's individual divisions and remainders.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem maintenanceMask : ∀ f : BitVec 8, maintenanceFlags f ↔
    f &&& 3 = 0 ∧ f &&& 4 ≠ 0 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem paymentMask : ∀ f : BitVec 8, paymentFlags f ↔
    f &&& 7 = 3 ∧ f &&& 8 ≠ 0 := by decide +kernel

end NiuePay.Batch
