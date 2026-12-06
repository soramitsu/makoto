  -- With a complete header buffer, the full-width store is the returning path.
  have hcap : 23 ≤ cap := by bv_omega
  have hnecap : cap ≠ 23 := by bv_omega
  have hspare : (7 : BitVec 64) ≤ cap - 23 := by bv_omega
  have hneq : cap - 23 ≠ 7 := by bv_omega
  have h23 : 23 < cap := by bv_omega
  have h24 : 24 < cap := by bv_omega
  have h25 : 25 < cap := by bv_omega
  have h26 : 26 < cap := by bv_omega
  have h27 : 27 < cap := by bv_omega
  have h28 : 28 < cap := by bv_omega
  have h29 : 29 < cap := by bv_omega
  have h30 : 30 < cap := by bv_omega
  simp_all [run]
  -- Each possible address in the store corresponds to one little-endian byte.
  by_cases h : j - 23#64 < 8#64
  · have pos : j = 23#64 ∨ j = 24#64 ∨ j = 25#64 ∨ j = 26#64 ∨
        j = 27#64 ∨ j = 28#64 ∨ j = 29#64 ∨ j = 30#64 := by bv_omega
    rcases pos with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [← BitVec.setWidth_ushiftRight_eq_extractLsb]
  · simp [h, show j ≠ 23#64 by bv_omega, show j ≠ 24#64 by bv_omega,
      show j ≠ 25#64 by bv_omega, show j ≠ 26#64 by bv_omega,
      show j ≠ 27#64 by bv_omega, show j ≠ 28#64 by bv_omega,
      show j ≠ 29#64 by bv_omega, show j ≠ 30#64 by bv_omega]
