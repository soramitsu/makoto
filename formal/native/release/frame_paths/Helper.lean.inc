def At@0@ (sp : BitVec 64) : Prop := ((sp-@2@) ≠ 0 ∧ (sp-@2@) ≤ 0xffffffffffffffff-@3@ ∧ (sp-@4@) ≤ (sp-@2@) ∧ (sp-@2@)+@3@ ≤ sp) ∧ WriteFrame.propositionOf Norito.Release.Crc64Progress.helperReturns
theorem finishes@0@ (sp : BitVec 64) (room : @1@ < sp) : At@0@ sp := by
  unfold At@0@
  constructor
  · bv_omega
  · exact Norito.Release.Crc64Progress.helperReturns
