theorem validatorArgs : (@0@ : List Nat) = [0xaa0003f3,0x910003e0,0xd2800001,0xaa1403e2] := by decide +kernel
theorem validatorSpan (n : Nat) : 0 ≤ n ∧ n ≤ n := by omega
theorem wrongWordFallthrough : condTarget @1@ @2@ 3 = none := by decide +kernel
theorem wrapperCallInputs : (@3@ : List Nat) = [0xd10083ff,0xa9017bfd,0x910043fd,0x3dc00000,0x3d8003e0,0x910003e0] := by decide +kernel
theorem wrapperDescriptorDomain (sp base size : Nat) (stack : 32 ≤ sp ∧ sp < limit ∧ sp%16=0)
    (src : base+size < limit) (loans : Apart (sp-32) 32 base size) :
    Within (sp-32) 32 (sp-32) 16 ∧ (sp-32)%16=0 ∧ Apart (sp-32) 16 base size ∧
    Within base size base size := by
  simp only [Within,Apart] at *; omega
theorem wrapperMarshal (read : Nat → Nat) (s : Marshal) :
    marshal read s @3@ = some (⟨s.sp-32,s.regs 1,s.regs 2⟩,
      (read (s.regs 0),read (s.regs 0+8))) := by
  simp [marshal, marshalOp, subSP, addSP, bits, guard, failure, setNat, List.foldlM] 
theorem assignMarshal (read : Nat → Nat) (s : Marshal) :
    marshal read s @4@ = some (⟨s.sp-48,0,read (s.regs 1+8)⟩,
      (read (s.regs 1),read (s.regs 1+8))) := by
  simp [marshal, marshalOp, subSP, addSP, bits, guard, failure, setNat, List.foldlM]
theorem assignValidationGuard (n : Nat) : assignCalls @5@ @6@ @7@ n = some @8@ ↔ n ≤ 65535 := by
  change (some (if n / 65536 = 0 then @8@ else @9@) = some @8@) ↔ _
  simp only [Option.some.injEq]
  split <;> omega
theorem assignDescriptorDomain (sp base size : Nat) (stack : 48 ≤ sp ∧ sp < limit ∧ sp%16=0)
    (src : base+size < limit) (loans : Apart (sp-48) 48 base size) :
    Within (sp-48) 48 (sp-48) 16 ∧ (sp-48)%16=0 ∧ Apart (sp-48) 16 base size ∧
    Within base size base size := by
  simp only [Within,Apart] at *; omega
