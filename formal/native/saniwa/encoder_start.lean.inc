have tagWord (x : BitVec 32) : (x.setWidth 64).extractLsb' 0 32 = x := by
  rw [BitVec.extractLsb'_setWidth_of_le (by decide), BitVec.extractLsb'_eq_self]
have sameTag (x : BitVec 32) : (x.setWidth 64 == (2 : BitVec 64)) = (x == 2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega
dsimp only
simp (disch := decide +kernel) only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb', BitVec.extractLsb'_eq_self]
simp only [tagWord,sameTag,asBool]
