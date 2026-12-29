def gate@0@ : Gate := ⟨@1@, [@2@], @3@⟩
theorem cert@0@ : GateReturns @4@ gate@0@ := by
  intro slide s valid
  change load64 s.mem (s.reg 29 + @3@) = guardValue s.mem (slide + @4@) at valid
  obtain ⟨ops, decoded, dest, _⟩ := guard@0@Effect slide s
  refine ⟨ops, decoded, ?_⟩
  simpa only [if_pos valid.symm] using dest
