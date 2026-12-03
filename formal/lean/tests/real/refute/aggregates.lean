import MakotoPkg.Goals

/-! Counterexamples to the `aggregates` overflow goals that must stay open. Neither
`bump` nor the call it summarizes has a contract bounding the field it increments. -/

namespace RealRefute.Aggregates

open MakotoPkg.m_main

-- `p.x + 1` in `bump` at p.x = 2^31 - 1.
theorem refute_G1 : ¬ MakotoPkg.Goals.G1 := by
  unfold MakotoPkg.Goals.G1
  intro h
  have := h ⟨2147483647, 0⟩ 2147483647 (by decide) rfl (by decide)
  omega

-- `q.x + 9` in `main` after `bump(&mut q)`: the write-back `cw4_0` is unconstrained
-- beyond its well-formedness, so q.x = 2^31 - 1 is possible.
theorem refute_G7 : ¬ MakotoPkg.Goals.G7 := by
  unfold MakotoPkg.Goals.G7
  intro h
  have := h ⟨0, 2⟩ ⟨0, 2⟩ ⟨0, 2⟩ ⟨0, 2⟩ ⟨0, 2⟩ ⟨2147483647, 0⟩ ⟨2147483647, 0⟩ 2147483647
    rfl (by decide) rfl (by decide) rfl (by decide) (by decide) rfl (by decide) rfl rfl (by decide)
  omega

end RealRefute.Aggregates
