theorem utf@0@ : @7@Makoto.Utf8.scalar 0 128 192 [195, @8@] := by simp [Makoto.Utf8.scalar,Makoto.Utf8.tailCount,Makoto.Utf8.lower,Makoto.Utf8.upper]
theorem site@0@ (sp : Nat) (aligned : sp%16=0) (fits : sp+@1@<2^64) :
  ((sp+@2@)%8=0) ∧ (sp+@2@+16≤sp+@1@) ∧ (sp+@3@+@4@≤sp+@1@) ∧ (sp+@3@+@4@≤sp+@2@ ∨ sp+@2@+16≤sp+@3@) ∧ ((@5@:Nat) ≤ @6@) ∧ ((@6@:Nat) ≤ @4@) := by omega
