intros
rename_i native source observe
have effects : native = source := by decide +kernel
exact ⟨by decide +kernel, effects, congrArg observe effects⟩
