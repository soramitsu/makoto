import ClosureVectorUnpack

/-! The integer slice primitive starts from zero. GMP tests each bit of
    a signed integer as if it had infinite two's complement extension. -/
namespace NiuePay.ClosureVectorRuntime
open NiuePay.ClosureVectorNumber NiuePay.ClosureVectorUnpack
set_option autoImplicit false
set_option maxHeartbeats 2000000

def test (z : Int) (i : Nat) : Bool :=
  (z % (↑(2^(i+1) : Nat) : Int)).toNat.testBit i

theorem truncation (z : Int) (w i : Nat) (h : i < w) :
    test z i = (low w z).getLsbD i := by
  have div : (↑(2^(i+1) : Nat) : Int) ∣ (↑(2^w : Nat) : Int) := by
    refine ⟨↑(2^(w-(i+1)) : Nat),?_⟩
    rw [← Int.natCast_mul, ← Nat.pow_add, Nat.add_sub_of_le h]
  unfold test
  rw [← Int.emod_emod_of_dvd z div]
  have pos : (0:Int) ≤ (↑(2^(i+1) : Nat) : Int) := Int.natCast_nonneg _
  have nw : (0:Nat) < 2^w := Nat.pow_pos (by decide)
  rw [Int.toNat_emod (Int.emod_nonneg _ (by omega)) pos,Int.toNat_natCast,
      Nat.testBit_mod_two_pow,low,BitVec.getLsbD_ofNat]
  simp [h]

def slice (w : Nat) (z : Int) : Nat → BitVec w
  | 0 => 0
  | i+1 => if test z i then slice w z i ||| (1#w <<< i) else slice w z i

theorem copied (w : Nat) (z : Int) (count j : Nat) (h : j < w) :
    (slice w z count).getLsbD j = (decide (j < count) && test z j) := by
  induction count with
  | zero => simp [slice]
  | succ i ih =>
    have mask : (1#w <<< i).getLsbD j = decide (j = i) := by
      rw [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_one]
      have hw : 0 < w := by omega
      by_cases k : j < i
      · simp [k,Nat.ne_of_lt k]
      · by_cases eq : j = i
        · subst j
          simp [h,hw]
        · simp [k,eq,show j-i ≠ 0 by omega]
    rw [slice]
    split
    · rw [BitVec.getLsbD_or,ih,mask]
      grind
    · rw [ih]
      grind

theorem getSlice (w : Nat) (z : Int) : slice w z w = BitVec.ofInt w z := by
  rw [← lowBits]
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [copied _ _ _ _ h,truncation _ w i h]
  simp [h]

theorem parity (z : Int) : (slice 1 z 1).toNat = 1 ↔ z % 2 = 1 := by
  rw [getSlice, BitVec.toNat_ofInt]
  change (z % 2).toNat = 1 ↔ z % 2 = 1
  omega

theorem satSlice (w : Nat) (u : Bool) (z : Int) :
    (slice w (max (lo w u) (min z (hi w u))) w,
      decide (z < lo w u ∨ z > hi w u)) = emittedSat w u z := by
  rw [getSlice,sat,specSat]

def mask (size : Nat) : Nat :=
  if 64-size ≥ 64 then 0 else (2^64-1) >>> (64-size)

theorem masks (w : Nat) (ok : w = 16 ∨ w = 32 ∨ w = 64) :
    let f := format w
    mask f.frac = 2^f.frac-1 ∧ mask f.exponent = 2^f.exponent-1 := by
  rcases ok with rfl|rfl|rfl <;> decide

theorem exponentRange (w : Nat) (ok : w = 16 ∨ w = 32 ∨ w = 64) (x : Nat) :
    let f := format w
    let n : Int := (fields cSlice f x).exp
    (-1023:Int) ≤ n-f.bias ∧ n-f.bias ≤ 1024 ∧ -(f.frac:Int) ≥ -52 ∧
      (1000000:Int) < 2^63 := by
  dsimp only
  rw [extracted]
  rcases ok with rfl|rfl|rfl <;> simp [fields,sailSlice,format] <;> omega

#print axioms truncation
#print axioms copied
#print axioms getSlice
#print axioms parity
#print axioms satSlice
#print axioms masks
#print axioms exponentRange
end NiuePay.ClosureVectorRuntime
