
theorem overlapping_mutable_state :
    arguments @0@ @1@ (atPC (@0@-4)) (atPC @0@) (depth @0@) @2@ (fp @0@)
      = some (@3@,@4@) ∧ valid (depth @0@) (@3@) (@4@) 32 64 ∧
    ∃ before after, CompressorWrites before after (4096-(depth @0@ : Int)) (@5@) 32 ∧
      ¬ SameGuard before after (@5@) := by
  refine ⟨by decide +kernel, by decide +kernel, fun _ => 0,
    fun p => if p = @5@ then 1 else 0, ?_, ?_⟩
  · intro p _ outside
    have hp : p ≠ @5@ := by omega
    simp [hp]
  · intro h
    have wrong := h 0 (by decide) (by decide)
    simp at wrong
