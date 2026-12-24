import Std

/-! Helpers for the independently emitted effect equalities.
The two vectors in a comparison can start with unrelated contents.
Trimming discards the unmodified high bits after each lane update. -/
namespace NiuePay.Effects
set_option autoImplicit false

theorem trim {n m k : Nat} (a : BitVec n) (b : BitVec m) (c : BitVec k) :
    (((a ++ b) ++ c).extractLsb' 0 (m+k)) = b ++ c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and,Nat.zero_add,
    BitVec.getLsbD_append]
  split
  · rfl
  · rw [if_pos (by omega : i-k < m)]

theorem high (a : BitVec 32) :
    (a.setWidth 64 >>> 31) = (a.extractLsb' 31 1).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb',hi,decide_true,Bool.true_and]
  by_cases h : i = 0
  · subst i
    simp
  · have ge : 32 ≤ 31+i := by omega
    simp [BitVec.getLsbD_of_ge a _ ge]

theorem full (a : BitVec 64) : a &&& (18446744073709551615 : BitVec 64) = a := by
  exact BitVec.and_allOnes

#print axioms trim
#print axioms high
#print axioms full
end NiuePay.Effects
