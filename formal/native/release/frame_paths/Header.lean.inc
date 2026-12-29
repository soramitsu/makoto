def At@0@ (sp : BitVec 64) : Prop := ∀ bytes : BitVec 128, WriteFrame.HeaderDone @2@
theorem finishes@0@ (sp : BitVec 64) (room : @1@ < sp) : At@0@ sp := by
  unfold At@0@
  intro bytes
  have h : HeaderGuards@3@.valid @2@ = true := by
    unfold HeaderGuards@3@.valid
    simp <;> bv_omega
  obtain ⟨run,ret⟩ := HeaderProgress.@3@.entryReturns @2@ h
  exact ⟨_,_,_,Or.@4@ run,ret⟩
