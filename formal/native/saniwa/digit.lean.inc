-- Every cast and shift selects the same nibble on the source and ARM64 paths.
have nibble (s : Nat) :
    ∃ n : Nat, n < 16 ∧
      (((x0.setWidth 16).setWidth 17 >>> s) &&& 15) = BitVec.ofNat 17 n ∧
      ((((x0.setWidth 16 >>> s).setWidth 8).setWidth 17) &&& 15) = BitVec.ofNat 17 n ∧
      ((x0.setWidth 16 >>> s).setWidth 8 &&& 15) = BitVec.ofNat 8 n ∧
      (((x0.setWidth 16).setWidth 64 >>> s) &&& 15) = BitVec.ofNat 64 n ∧
      ((((x0.setWidth 16).setWidth 64 >>> s).setWidth 32) &&& 15) = BitVec.ofNat 32 n := by
  let x := x0.setWidth 16
  let n := x.toNat / 2^s % 16
  have small : n < 16 := Nat.mod_lt _ (by decide)
  have bound := x.isLt
  have mask (u : Nat) : u &&& 15 = u % 16 := Nat.and_two_pow_sub_one_eq_mod u 4
  refine ⟨n,small,?_,?_,?_,?_,?_⟩ <;> apply BitVec.eq_of_toNat_eq
  all_goals change _ = n % _
  all_goals rw [show x0.setWidth 16 = x from rfl]
  all_goals simp (disch := omega) [BitVec.toNat_setWidth,mask,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt, n] <;> omega
by_cases typed : x0.setWidth 32 = (x0.setWidth 16).setWidth 32
· by_cases valid : x1 < 4
  · have indices : x1=0 ∨ x1=1 ∨ x1=2 ∨ x1=3 := by bv_omega
    rcases indices with h|h|h|h
    all_goals
      have hs := nibble (4*(3-x1.toNat))
      rw [h] at hs ⊢
      simp [typed] at hs ⊢
      obtain ⟨n,hn,m1,m2,m3,m4,m5⟩ := hs
      simp only [m1,m2,m3,m4,m5]
      have digits : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨
          n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 := by omega
      rcases digits with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
  · have large : ¬ x1 ≤ 3 := by bv_omega
    dsimp only
    simp only [typed, valid, large, decide_false, Bool.and_false, Bool.false_and, Bool.not_false, Bool.true_or, Bool.or_false, beq_self_eq_true] <;> rfl
· simp [typed]
