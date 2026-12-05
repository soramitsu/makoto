import MakotoPkg.Goals

/-! Counterexample to the `factorial` overflow goal that must stay open. The recursive
call's postcondition gives only `r ≥ 1`, so `n * r` overflows at n = 20,
r = 2^64 - 1. -/

namespace RealRefute.Factorial

theorem refute_G5 : ¬ MakotoPkg.Goals.G5 := by
  unfold MakotoPkg.Goals.G5
  intro h
  have := h 20 false 19 18446744073709551615 18446744073709551615 18446744073709551615
    (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
    rfl rfl (by decide)
  omega

end RealRefute.Factorial
