def At@0@ (sp : BitVec 64) : Prop := ∀ crc hOut hSchema : BitVec 64, ∀ bytes : BitVec 128, WriteFrame.Done @2@ hOut hSchema bytes
theorem finishes@0@ (sp : BitVec 64) (room : @1@ < sp) : At@0@ sp := by
  unfold At@0@
  intro crc hOut hSchema bytes
  apply WriteFrame.nativeReturns
  unfold WritePaths.valid
  simp <;> bv_omega
