have mask7 (x : BitVec 64) : (x >>> (7:BitVec 64)) &&& 144115188075855871 = x >>> (7:BitVec 64) := by
  apply BitVec.eq_of_toNat_eq
  change (x.toNat >>> 7) &&& (2^57-1) = x.toNat >>> 7
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  have := x.isLt
  omega
have mask14 (x : BitVec 64) : (x >>> (14:BitVec 64)) &&& 1125899906842623 = x >>> (14:BitVec 64) := by
  apply BitVec.eq_of_toNat_eq
  change (x.toNat >>> 14) &&& (2^50-1) = x.toNat >>> 14
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  have := x.isLt
  omega
have rawTest (x : BitVec 64) :
    ((x >>> (14 : BitVec 64)) != (0 : BitVec 64)) = decide ((128 : BitVec 64) ≤ x >>> (7 : BitVec 64)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_eq, BitVec.le_def]
  rw [show (x >>> (14:BitVec 64) ≠ 0) ↔ _ from not_congr BitVec.toNat_eq]
  change ¬x.toNat >>> 14 = 0 ↔ 128 ≤ x.toNat >>> 7
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  omega
have asBool (c : Bool) : ((if c then (1:BitVec 1) else 0) != 0) = c := by cases c <;> rfl
have cap (a : BitVec 64) : ¬ (128 : BitVec 64) ≤ (((((((((a >>> (7 : BitVec 64)) >>> (7 : BitVec 64)) >>> (7 : BitVec 64)) >>> (7 : BitVec 64)) >>> (7 : BitVec 64)) >>> (7 : BitVec 64)) >>> (7 : BitVec 64)) >>> (7 : BitVec 64)) >>> (7 : BitVec 64)) := by
  change ¬128 ≤ (((((((((a.toNat >>> 7) >>> 7) >>> 7) >>> 7) >>> 7) >>> 7) >>> 7) >>> 7) >>> 7)
  simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  have := a.isLt
  omega
dsimp only
