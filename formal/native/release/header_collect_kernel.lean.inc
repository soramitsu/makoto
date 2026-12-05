import Lean
import Std.Tactic.BVDecide
import HeaderWire
namespace HeaderStoreWordBits
open Norito.Release.HeaderContract (word)

private theorem assembledBits (n : BitVec 64) (f : Nat → BitVec 8) (o : Nat)
    (bytes : ∀ j < 8, f (o+j) = (n >>> (j*8)).setWidth 8)
    (k : Nat) (bound : k ≤ 8) (i : Nat) (bit : i < 64) :
    (word f o k).getLsbD i = (decide (i < k*8) && n.getLsbD i) := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [word, BitVec.getLsbD_or, ih (by omega), bytes k (by omega)]
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    by_cases lo : i < k*8
    · simp [lo, show i < (k+1)*8 by omega]
    · have pos : k*8 ≤ i := by omega
      have offset : i-k*8+k*8=i := by omega
      have narrow : i-k*8 < 64 := by omega
      have tail : i-k*8 < 8 ↔ i < (k+1)*8 := by omega
      simp [lo, bit, narrow, offset, tail, Nat.add_comm (k*8)]

theorem assembled (n : BitVec 64) (f : Nat → BitVec 8)
    (bytes : ∀ j < 8, f (23+j) = (n >>> (j*8)).setWidth 8) : Norito.Release.HeaderContract.word f 23 8 = n := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i bit
  simpa [bit] using assembledBits n f 23 bytes 8 (by decide) i bit

#print axioms assembled
end HeaderStoreWordBits
