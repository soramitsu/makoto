  -- An unsigned fitted eight-byte range makes every generated store address valid.
  have hne : cap ≠ off := by bv_omega
  have hspare : (7 : BitVec 64) ≤ cap - off := by bv_omega
  have hneq : cap - off ≠ 7 := by bv_omega
  have h0 : off < cap := by bv_omega
  have h1 : off + 1#64 < cap := by bv_omega
  have h2 : off + 2#64 < cap := by bv_omega
  have h3 : off + 3#64 < cap := by bv_omega
  have h4 : off + 4#64 < cap := by bv_omega
  have h5 : off + 5#64 < cap := by bv_omega
  have h6 : off + 6#64 < cap := by bv_omega
  have h7 : off + 7#64 < cap := by bv_omega
  simp_all [run, -BitVec.toNat_sub, -BitVec.toNat_mul]
  -- Relative addresses select the same byte even when j lies below the base.
  have addr (k : BitVec 64) : (j = off + k) ↔ j - off = k := by bv_omega
  have base : (j = off) ↔ j - off = 0#64 := by bv_omega
  simp only [addr, base]
  generalize j-off = i
  by_cases window : i < 8#64
  · have cases : i = 0#64 ∨ i = 1#64 ∨ i = 2#64 ∨ i = 3#64 ∨
        i = 4#64 ∨ i = 5#64 ∨ i = 6#64 ∨ i = 7#64 := by bv_omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [← BitVec.setWidth_ushiftRight_eq_extractLsb]
  · simp [window, show i ≠ 0#64 by bv_omega, show i ≠ 1#64 by bv_omega,
      show i ≠ 2#64 by bv_omega, show i ≠ 3#64 by bv_omega,
      show i ≠ 4#64 by bv_omega, show i ≠ 5#64 by bv_omega,
      show i ≠ 6#64 by bv_omega, show i ≠ 7#64 by bv_omega]
