dsimp only
generalize hk : x1.setWidth 32 = k
by_cases h : k < @width
· by_cases zero : k = 0
  · rw [zero]
    simp
  · have pos : (0 : BitVec 32) < k := by
      apply BitVec.lt_def.mpr
      change 0 < k.toNat
      have nz : k.toNat ≠ 0 := fun h0 => zero (BitVec.eq_of_toNat_eq h0)
      omega
    have upper : k ≤ @width := BitVec.le_of_lt h
    have dual : (@width : BitVec 32) - k < @width := by
      apply BitVec.lt_def.mpr
      rw [BitVec.toNat_sub_of_le upper]
      have := BitVec.lt_def.mp pos
      change @width - k.toNat < @width
      omega
    have mask (x : BitVec @width) : (x &&& @mask).toNat = x.toNat % @width := by
      rw [BitVec.toNat_and]
      change x.toNat &&& (2^@power - 1) = x.toNat % 2^@power
      exact Nat.and_two_pow_sub_one_eq_mod _ _
    have bound := BitVec.lt_def.mp h
    change k.toNat < @width at bound
    have low : @count &&& @mask = @extended := by
      apply BitVec.eq_of_toNat_eq
      rw [mask]
      first
      | exact Nat.mod_eq_of_lt bound
      | have eq := congrArg BitVec.toNat hk
        simp at eq ⊢
        omega
    have neg : ((0 : BitVec @width) - @extended) &&& @mask = @inverse := by
      apply BitVec.eq_of_toNat_eq
      rw [mask]
      try rw [BitVec.toNat_setWidth_of_le (by decide)]
      rw [BitVec.toNat_sub_of_le upper]
      simp
      have positive := BitVec.lt_def.mp pos
      change 0 < k.toNat at positive
      omega
    simp only [h, upper, dual, pos, low, neg, decide_true, Bool.true_and, Bool.not_true,
      Bool.false_or, if_true, Bool.and_self@shrink]
    all_goals simp
· simp only [h, decide_false, Bool.and_false, Bool.false_and, Bool.not_false, Bool.true_or, Bool.true_and]
