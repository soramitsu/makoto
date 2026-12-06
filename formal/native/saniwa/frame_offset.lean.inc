-- The optimized alignment guard compares x xor (x-1) with x-1.
-- The source tests their bitwise AND for zero. Their low bits differ, so
-- dividing both sides by two reduces the even case to a smaller input.
have trick (n : Nat) (positive : 0 < n) : n-1 < (n ^^^ (n-1)) ↔ n &&& (n-1) = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have xorH := Nat.xor_div_two (a := n) (b := n-1)
    have andH := Nat.and_div_two (a := n) (b := n-1)
    have andL := Nat.and_mod_two_eq_one (a := n) (b := n-1)
    have xorL := Nat.xor_mod_two_eq_one (a := n) (b := n-1)
    by_cases even : n%2 = 0
    · have nonzero : 0 < n/2 := by omega
      have recur := ih (n/2) (by omega) nonzero
      rw [show (n-1)/2 = n/2-1 by omega] at xorH andH
      omega
    · rw [show (n-1)/2 = n/2 by omega, Nat.xor_self] at xorH
      rw [show (n-1)/2 = n/2 by omega, Nat.and_self] at andH
      omega
have align (x : BitVec 64) (hn : x ≠ 0) : x-1 < x ^^^ (x-1) ↔ x &&& (x-1) = 0 := by
  have positive : 0 < x.toNat := Nat.pos_of_ne_zero (fun h => hn (BitVec.eq_of_toNat_eq h))
  have normal := BitVec.toNat_sub_of_le (x := x) (y := 1) (by exact positive)
  rw [BitVec.lt_def, BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_xor, normal]
  exact trick x.toNat positive
have gate (x : BitVec 64) : (decide ((x ^^^ (x-1)) >= x-1) && !(x ^^^ (x-1) == x-1)) =
    ((x != 0) && ((x &&& (x-1)) == 0)) := by
  by_cases z : x = 0
  · subst x; decide +kernel
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne, beq_iff_eq]
    rw [← align x z]
    bv_omega
have asBool (c : Bool) : ((if c then (1:BitVec 1) else 0) != 0) = c := by cases c <;> rfl
have one (x : BitVec 64) : decide ((1 : BitVec 64) ≤ x) = !(x == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  bv_omega
have nine (x : BitVec 64) : decide ((9 : BitVec 64) ≤ x) = !decide (x ≤ 8) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  bv_omega
@resultProjection
simp only [gate,one,nine]
simp only [bne]
rcases Bool.eq_false_or_eq_true (decide (x0.setWidth 32 < (3 : BitVec 32))) with ht|ht <;> simp only [ht] <;> try rfl
all_goals rcases Bool.eq_false_or_eq_true (x1 == 0) with h|h <;> simp only [h] <;> try rfl
all_goals rcases Bool.eq_false_or_eq_true ((x1 &&& (x1-1)) == 0) with h|h <;> simp only [h] <;> try rfl
all_goals rcases Bool.eq_false_or_eq_true (x0.setWidth 32 == 2) with h|h <;> simp only [h] <;> try rfl
all_goals rcases Bool.eq_false_or_eq_true (decide (x1 ≤ (8 : BitVec 64))) with h|h <;> simp only [h] <;> try rfl
all_goals rcases Bool.eq_false_or_eq_true (x1 == 16) with h|h <;> simp only [h] <;> try rfl
all_goals rcases Bool.eq_false_or_eq_true (x1 == 32) with h|h <;> simp only [h] <;> first | rfl | (solve | simp) | (simp_all <;> rfl)
