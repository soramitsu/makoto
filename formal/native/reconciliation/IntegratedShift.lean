import Std

/-! Natural-number semantics of the LP64 Sail GMP arithmetic right shift.
    The logical quotient produces a canonical nonnegative magnitude.
    Each mpz_setbit is an update to this same accumulator. -/
namespace NiuePay.IntegratedShift
set_option autoImplicit false

def fill (w : Nat) : Nat → Nat → Nat
  | 0, x => x
  | j+1, x => fill w j (x ||| 2^(w-(j+1)))

def shifted (w x amount : Nat) :=
  let j := min amount w
  let quotient := x >>> j
  if 0 < w && x.testBit (w-1) then fill w j quotient else quotient

theorem positions (w count : Nat) (small : count ≤ w) (x i : Nat) :
    (fill w count x).testBit i =
      (x.testBit i || decide (i < w ∧ w ≤ i+count)) := by
  induction count generalizing x with
  | zero => simp only [fill, Nat.add_zero]; simp [show ¬ (i < w ∧ w ≤ i) by omega]
  | succ j ih =>
    rw [fill,ih (by omega),Nat.testBit_or,Nat.testBit_two_pow,Bool.or_assoc]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp
    omega

theorem safeIndex {w j amount : Nat} (live : 0 < j) (le : j ≤ min amount w) :
    j ≤ w ∧ w-j < w ∧ (w:Int) - j = ↑(w-j) := by omega

theorem exactMagnitude {w : Nat} (x : BitVec w) (n : Nat) :
    shifted w x.toNat n = (x.sshiftRight n).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.testBit_toNat,BitVec.getLsbD_sshiftRight]
  simp only [shifted, BitVec.testBit_toNat, ← BitVec.msb_eq_getLsbD_last]
  have quotient : (x.toNat >>> min n w).testBit i =
      (if n + i < w then x.getLsbD (n+i) else false) := by
    rw [Nat.testBit_shiftRight,BitVec.testBit_toNat]
    split
    · rw [Nat.min_eq_left (by omega)]
    · rw [BitVec.getLsbD_eq_getElem?_getD,getElem?_def,dif_neg (by omega)]
      rfl
  by_cases inRange : i < w
  · have h : 0 < w := by omega
    simp only [h,decide_true,Bool.true_and,
      show ¬ w ≤ i by omega,decide_false,Bool.not_false]
    cases sign : x.msb
    · simp [quotient]
    · simp only [↓reduceIte,positions _ _ (Nat.min_le_right _ _),quotient]
      split
      · simp [show ¬ (i < w ∧ w ≤ i + min n w) by omega]
      · simp [inRange, show w ≤ i + min n w by omega]
  · split <;> simp [positions _ _ (Nat.min_le_right _ _),quotient,inRange,
      show w ≤ i by omega,show ¬ n+i < w by omega]

theorem fullRange {w : Nat} (x : BitVec w) (n : Nat) :
    shifted w x.toNat n < 2^w ∧
    (BitVec.ofNat w (shifted w x.toNat n)).toInt = x.toInt >>> n := by
  rw [exactMagnitude,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.toInt_sshiftRight]
  exact ⟨(x.sshiftRight n).isLt,rfl⟩

/-- The nonnegative GMP magnitude for the amount must survive mpz_get_ui.
    The upper bound permits every representable LP64 unsigned amount. -/
theorem converted {w : Nat} (x : BitVec w) (n : Nat) (fit : n < 2^64) :
    shifted w x.toNat (n % 2^64) = (x.sshiftRight n).toNat := by
  rw [Nat.mod_eq_of_lt fit,exactMagnitude]

#print axioms positions
#print axioms safeIndex
#print axioms exactMagnitude
#print axioms fullRange
#print axioms converted
end NiuePay.IntegratedShift
