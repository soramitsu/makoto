
theorem span_admit (pos width size lim : Nat) (word : lim < 2^64) :
    (pos ≤ lim ∧ width ≤ lim-pos ∧ size ≤ lim-(pos+width)) ↔
    (pos+width+size ≤ lim ∧ pos+width+size < 2^64) := by omega

theorem fixedTextEncoding (v : BitVec 64) (small : v < 65536) :
    (((v.setWidth 8).zeroExtend 64) ||| ((((v >>> 8).setWidth 8).zeroExtend 64) <<< 8)) = v := by
  bv_decide

theorem disjointBulk (dst src size : Nat) (positive : 0 < size)
    (separate : dst+size ≤ src ∨ src+size ≤ dst) :
    dst ≠ src ∧ size ≤ (if src < dst then dst-src else src-dst) := by
  split <;> omega
