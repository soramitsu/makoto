namespace Calls@0@
theorem allFixed : loans.all (complete inputSize loans) = true := by decide +kernel
theorem callPreservesBytes (site : Loan) (member : site ∈ loans)
    (run : Run env f roots ⟨site.pc,d⟩ regs)
    (mapped : ∀ s ∈ loans, s.pc = site.pc →
        0 ≤ roots s.root+s.offset ∧ roots s.root+s.offset < 2^64)
    (privateStack : roots 31 + limit owns ≤ top-8)
    (separation : ∀ r, r ≠ 31 → roots r+parentSize r ≤ top-8 ∨ top ≤ roots r)
    (effect : ∀ i, roots 31-d ≤ i →
        (∀ r : Fin 32, 0 < inputSize site.dest r →
          i < (regs r).toNat ∨ ((regs r).toNat : Int)+inputSize site.dest r ≤ i) → b i = a i) :
    Norito.Release.LinkSlotMemory.savedBytes (α := BitVec 8) a b top :=
  Norito.Release.SlotCallJoint.intact initial edges certified (List.all_eq_true.mp allFixed _ member) member run
    mapped privateStack separation effect
#print axioms callPreservesBytes
@1@end Calls@0@
