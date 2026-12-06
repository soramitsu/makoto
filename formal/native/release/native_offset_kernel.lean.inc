import FramePrimitiveProjection
import Std.Tactic.BVDecide
namespace Norito.Release.FramePrimitives

/-- The predecessor comparison used by ARM64 detects powers of two. Halving
    removes the lowest bit of the XOR and AND in the same induction step. -/
private theorem powerTest (n : Nat) (pos : 0 < n) :
    n-1 < (n ^^^ (n-1)) ↔ n &&& (n-1) = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have halves := Nat.xor_div_two (a := n) (b := n-1)
    have mask := Nat.and_div_two (a := n) (b := n-1)
    have low : (n ^^^ (n-1)) % 2 = 1 := Nat.xor_mod_two_eq_one.mpr (by omega)
    have clear : (n &&& (n-1)) % 2 ≠ 1 := by
      intro one
      have both := Nat.and_mod_two_eq_one.mp one
      omega
    by_cases even : n % 2 = 0
    · have hpred : (n-1)/2 = n/2-1 := by omega
      rw [hpred] at halves mask
      have small := ih (n/2) (by omega) (by omega)
      omega
    · have hpred : (n-1)/2 = n/2 := by omega
      rw [hpred, Nat.xor_self] at halves
      rw [hpred, Nat.and_self] at mask
      omega

private theorem validAlignment (a : BitVec 64) :
    (a-1 < a ^^^ (a-1)) ↔ ¬ (a=0 ∨ a &&& (a-1) ≠ 0) := by
  by_cases az : a = 0
  · subst a; decide
  have nz : a.toNat ≠ 0 := by intro e; exact az (BitVec.eq_of_toNat_eq e)
  have pred : (a-1).toNat = a.toNat-1 := by
    rw [BitVec.toNat_sub_of_le (by change (1:Nat) ≤ a.toNat; omega)]
    rfl
  change (a-1).toNat < (a ^^^ (a-1)).toNat ↔ _
  rw [BitVec.toNat_xor, pred, powerTest _ (by omega)]
  have mask : a &&& (a-1) = 0 ↔ (a.toNat &&& (a.toNat-1)) = 0 := by
    rw [BitVec.toNat_eq, BitVec.toNat_and, pred]
    rfl
  rw [← mask]
  constructor
  · exact fun eq disj => disj.elim az (fun different => different eq)
  · intro allowed
    exact Classical.byContradiction fun unequal => allowed (Or.inr unequal)

theorem offsetCorrect (arg a : BitVec 64) (domain : arg.setWidth 32 < (3 : BitVec 32)) :
    ((offsetNative arg a).1 && ((offsetNative arg a).2 == offsetValue (arg.setWidth 32) a)) = true := by
  have good := validAlignment a
  simp only [offsetNative, offsetValue, domain, decide_true, if_true, Bool.true_and, beq_iff_eq]
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
             Bool.not_eq_false', beq_iff_eq]
  by_cases bad : a = 0 ∨ a &&& (a-1) ≠ 0
  · have denied : ¬ (a-1 < a ^^^ (a-1)) := fun b => good.mp b bad
    have refuse : ¬ (a ^^^ (a-1) ≥ a-1) ∨ a ^^^ (a-1) = a-1 := by bv_omega
    rw [if_pos refuse, if_pos bad]
  · have allow := good.mpr bad
    have refuse : ¬ (¬ (a ^^^ (a-1) ≥ a-1) ∨ a ^^^ (a-1) = a-1) := by bv_omega
    have small : (¬ a ≥ (9 : BitVec 64)) ↔ a ≤ 8 := by bv_omega
    rw [if_neg refuse, if_neg bad]
    by_cases tag : arg.setWidth 32 = 2
    · rw [if_pos tag, if_pos (Or.inl tag)]
    · rw [if_neg tag]
      by_cases short : a ≤ 8
      · rw [if_pos (small.mpr short), if_pos (Or.inr short)]
      · have neither : ¬ (arg.setWidth 32 = 2 ∨ a ≤ 8) := fun h => h.elim tag short
        rw [if_neg (fun h => short (small.mp h)), if_neg neither]
#print axioms offsetCorrect
end Norito.Release.FramePrimitives
