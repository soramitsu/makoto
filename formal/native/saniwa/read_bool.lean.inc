have asBool (c : Bool) : ((if c then (1:BitVec 1) else 0) != 0) = c := by cases c <;> rfl
have order (x y : BitVec 64) : (decide (x ≥ y) && !(x == y)) = decide (x > y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  bv_omega
have byte (b : BitVec 8) : decide (b.setWidth 64 ≥ (2 : BitVec 64)) = decide (b > 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  bv_omega
dsimp only
simp (disch := decide +kernel) only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb', BitVec.extractLsb'_eq_self]
simp only [asBool,order,byte]
by_cases out : x2 > x0
· by_cases over : x1 ≥ x2 <;> simp only [out,over,decide_true,decide_false] <;> first | rfl | simp
· by_cases over : x1 ≥ x2
  · simp only [out,over,decide_true,decide_false] <;> first | rfl | simp
  · have inbounds : x1 < x0 := by bv_omega
    have safe : x1+1 ≥ x1 := by bv_omega
    by_cases invalid : x32 x1 > (1 : BitVec 8) <;> simp only [out,over,inbounds,safe,invalid,decide_true,decide_false] <;> first | rfl | simp
