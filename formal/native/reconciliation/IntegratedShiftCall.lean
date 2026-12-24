import IntegratedShift

/-! LP64 conversion, carry-out and distinct storage for the repaired helper. -/
namespace NiuePay.IntegratedShiftCall
open IntegratedShift
set_option autoImplicit false

def mask (w : Nat) :=
  if 64-w ≥ 64 then 0 else (2^64-1 : Nat) >>> (64-w)

theorem maskExact (w : Nat) (le : w ≤ 64) : mask w = 2^w-1 := by
  unfold mask
  split
  · rw [show w = 0 by omega]
  · apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
    exact Bool.eq_iff_iff.mpr (by simp; omega)

def fromSmall (w : Nat) (v : BitVec 64) (n : Nat) :=
  shifted w (v.toNat &&& mask w) (n%2^64) % 2^64

theorem smallResult (w : Nat) (v : BitVec 64) (n : Nat) (width : w ≤ 64) (fit : n < 2^64) :
    fromSmall w v n = ((v.setWidth w).sshiftRight n).toNat := by
  rw [fromSmall,maskExact w width,Nat.and_two_pow_sub_one_eq_mod,← BitVec.toNat_setWidth,
      converted _ n fit]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) width))

/-- The helper reads the sign from the source after writing the quotient. -/
def replace (m : Nat → Nat) (ptr value : Nat) := fun a => if a = ptr then value else m a

def shiftInto (m : Nat → Nat) (dst src w n : Nat) :=
  let j := min (n % 2^64) w
  let out := replace m dst (m src >>> j)
  if 0 < w && (out src).testBit (w-1) then replace out dst (fill w j (out dst)) else out

theorem shiftMemory (m : Nat → Nat) (dst src w n : Nat) (independent : src ≠ dst)
    (canonical : m src < 2^w) (fit : n < 2^64) :
    shiftInto m dst src w n dst = ((BitVec.ofNat w (m src)).sshiftRight n).toNat ∧
    ∀ a, a ≠ dst → shiftInto m dst src w n a = m a := by
  constructor
  · rw [← exactMagnitude,BitVec.toNat_ofNat,Nat.mod_eq_of_lt canonical]
    simp [shiftInto,replace,independent,shifted,Nat.mod_eq_of_lt fit]
    split <;> simp [replace]
  · intro a different
    unfold shiftInto
    split <;> simp [replace,different]

def carry (w x n : Nat) :=
  if n = 0 ∨ w = 0 then false else if n ≥ w then x.testBit (w-1) else x.testBit (n-1)

def helper (w x n : Nat) := (shifted w x (n % 2^64),carry w x n)

theorem helperResult {w : Nat} (x : BitVec w) (n : Nat) (fit : n < 2^64) :
    helper w x.toNat n =
      ((x.sshiftRight n).toNat,if n = 0 ∨ w = 0 then false
        else x.getLsbD (min (n-1) (w-1))) := by
  rw [helper,converted x n fit]
  simp only [carry,BitVec.testBit_toNat]
  split
  · rfl
  split
  · rw [Nat.min_eq_right (by omega)]
  · rw [Nat.min_eq_left (by omega)]

theorem accessBound (w n : Nat) (nw : w ≠ 0) (nn : n ≠ 0) :
    (if n ≥ w then w-1 else n-1) < w := by split <;> omega

#print axioms maskExact
#print axioms smallResult
#print axioms shiftMemory
#print axioms helperResult
#print axioms accessBound
end NiuePay.IntegratedShiftCall
