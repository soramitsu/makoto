import MakotoPkg.Goals

/-! Counterexamples to the `faults` goals that must stay open. The sample has no
contracts, so each faultable operation is reachable with an operand that faults. -/

namespace RealRefute.Faults

-- `a + b` on i32 at a = b = 2^31 - 1.
theorem refute_G1 : ¬ MakotoPkg.Goals.G1 := by
  unfold MakotoPkg.Goals.G1
  intro h
  have := h 2147483647 2147483647 (by decide) (by decide)
  omega

-- `a - b` on i32 at a = -2^31, b = 1.
theorem refute_G2 : ¬ MakotoPkg.Goals.G2 := by
  unfold MakotoPkg.Goals.G2
  intro h
  have := h (-2147483648) 1 (by decide) (by decide)
  omega

-- `a * b` on u8 at a = b = 16.
theorem refute_G3 : ¬ MakotoPkg.Goals.G3 := by
  unfold MakotoPkg.Goals.G3
  intro h
  have := h 16 16 (by decide) (by decide)
  omega

-- `-a` on i32 at a = -2^31.
theorem refute_G4 : ¬ MakotoPkg.Goals.G4 := by
  unfold MakotoPkg.Goals.G4
  intro h
  have := h (-2147483648) (by decide)
  omega

-- `a / b` and `a % b` on i32 at b = 0.
theorem refute_G5 : ¬ MakotoPkg.Goals.G5 := by
  unfold MakotoPkg.Goals.G5
  intro h
  exact (h 0 0 (by decide) (by decide)).1 rfl

theorem refute_G6 : ¬ MakotoPkg.Goals.G6 := by
  unfold MakotoPkg.Goals.G6
  intro h
  exact (h 0 0 (by decide) (by decide)).1 rfl

-- Checked `<<` on u32 at k = 32, and the shift-count domain of the wrapping form.
theorem refute_G7 : ¬ MakotoPkg.Goals.G7 := by
  unfold MakotoPkg.Goals.G7
  intro h
  have := h 0 32 (by decide) (by decide)
  omega

-- The checked shift overflows at a = 2^32 - 1, k = 1.
theorem refute_G8 : ¬ MakotoPkg.Goals.G8 := by
  unfold MakotoPkg.Goals.G8
  intro h
  have := h 4294967295 1 (by decide) (by decide)
  revert this
  decide

theorem refute_G9 : ¬ MakotoPkg.Goals.G9 := by
  unfold MakotoPkg.Goals.G9
  intro h
  have := h 0 32 (by decide) (by decide)
  omega

-- `>>` on i64 at k = 64.
theorem refute_G10 : ¬ MakotoPkg.Goals.G10 := by
  unfold MakotoPkg.Goals.G10
  intro h
  have := h 0 64 (by decide) (by decide)
  omega

-- `a as u8` at a = -1.
theorem refute_G11 : ¬ MakotoPkg.Goals.G11 := by
  unfold MakotoPkg.Goals.G11
  intro h
  have := h (-1) (by decide)
  omega

-- `a[i]` and `a[i] = v` on the empty slice.
theorem refute_G12 : ¬ MakotoPkg.Goals.G12 := by
  unfold MakotoPkg.Goals.G12
  intro h
  have := h [] 0
    ⟨by decide, by decide, fun w0 h0 h1 => by simp only [Makoto.Seq.len, List.length_nil] at h1; omega⟩
    (by decide)
  revert this
  decide

theorem refute_G13 : ¬ MakotoPkg.Goals.G13 := by
  unfold MakotoPkg.Goals.G13
  intro h
  have := h [] 0 0
    ⟨by decide, by decide, fun w0 h0 h1 => by simp only [Makoto.Seq.len, List.length_nil] at h1; omega⟩
    (by decide) (by decide)
  revert this
  decide

-- `unreachable` on a path with no facts.
theorem refute_G14 : ¬ MakotoPkg.Goals.G14 := by
  unfold MakotoPkg.Goals.G14
  intro h
  exact h

end RealRefute.Faults
