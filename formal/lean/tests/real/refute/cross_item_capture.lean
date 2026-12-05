import MakotoPkg.Goals

/-! Counterexample to the lemma-call precondition in `cross_item_capture`. The lemma
`l` requires `forall |i| x == i`, which no `x` satisfies. -/

namespace RealRefute.CrossItemCapture

theorem refute_G2 : ¬ MakotoPkg.Goals.G2 := by
  unfold MakotoPkg.Goals.G2
  intro h
  have := h 0 1
  omega

end RealRefute.CrossItemCapture
