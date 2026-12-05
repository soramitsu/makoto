import MakotoPkg.Goals

/-! Counterexample to the first termination goal: the self-call `f(n)` evaluated
before `f(n - 1)` owes `n < n`. Lean also rejects the definition (checked by the
harness), so the goals are elaborated against the empty `Defs` module. -/

namespace RealRefute.WildcardMatchSelfCall

theorem refute_G1 : ¬ MakotoPkg.Goals.G1 := by
  unfold MakotoPkg.Goals.G1
  intro h
  have := h 1 (by decide)
  omega

end RealRefute.WildcardMatchSelfCall
