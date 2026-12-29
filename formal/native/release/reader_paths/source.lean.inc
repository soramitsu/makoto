theorem SYMBOLSource : LengthSigned.KINDPost [0] 0 1 0 1 TAG true ∧
    ¬ChangedSYMBOL.KINDPost [0] 0 1 0 1 TAG true := by
  have original := LengthReaders.signed [0] 0 1 LengthReaders.Kind.KIND TAG
  have sample : PrefixNative.entry [0] 0 1 (LengthReaders.mode .KIND TAG) = some (0,1) := by
    rw [PrefixNative.entryLink]; rfl
  dsimp only at original
  rw [sample] at original
  refine ⟨original,?_⟩
  simp [ChangedSYMBOL.KINDPost,MakotoPkg.m_payload.sf_prefix]
