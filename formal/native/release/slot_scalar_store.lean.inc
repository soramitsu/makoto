import StoreEffects
namespace Norito.Release.ScalarStore
open Norito.Release.StoreEffects

/-- Execute a physical store whose offset is bounded by the scalar codec proof. -/
theorem byteUnchanged {op : Store} {cap offset : W} {regs vec sp mem}
    (out top : Nat) (base : address op regs sp = BitVec.ofNat 64 out + offset)
    (loOfs : offset ≤ cap) (width : op.width ≤ cap.toNat-offset.toNat) (positive : 0 < op.width)
    (mapped : out+cap.toNat ≤ 2^64) (apart : out+cap.toNat ≤ top-8 ∨ top ≤ out)
    (p : W) (lo : top-8 ≤ p.toNat) (hi : p.toNat < top) : execute op regs vec sp mem p = mem p := by
  change offset.toNat ≤ cap.toNat at loOfs
  have ptr : (BitVec.ofNat 64 out).toNat = out := Nat.mod_eq_of_lt (by omega)
  have start : (address op regs sp).toNat = out+offset.toNat := by
    rw [base,BitVec.toNat_add_of_lt (by rw [ptr]; omega),ptr]
  apply outside <;> rw [start] <;> omega

end Norito.Release.ScalarStore
