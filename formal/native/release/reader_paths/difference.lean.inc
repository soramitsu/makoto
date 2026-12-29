theorem ALTERNATEDiffers : ∃ l : Fin 3,
    PrefixResult.getPrefix [0] 0 1 (LengthReaders.ORIGINAL l) ≠
    PrefixResult.getPrefix [0] 0 1 (ALTERNATE l) := by
  first | exact ⟨0,by decide +kernel⟩ | exact ⟨1,by decide +kernel⟩ | exact ⟨2,by decide +kernel⟩
