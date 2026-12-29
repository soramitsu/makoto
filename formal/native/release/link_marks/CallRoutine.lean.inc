namespace Calls@0@
open Norito.Release.SlotArguments Norito.Release.SlotCallLoans
def depth (p : Nat) : Nat := @1@
def facts (p : Nat) : List Fact := @2@
def f : Body := ⟨@0@,@3@,[@4@],depth,facts⟩
def loans : List Loan := [@5@]
def owns := @6@
def parentSize := inputSize @0@
theorem initial : entryOK f = true := by decide +kernel
theorem edges : f.code.all (localOK env f) = true := by decide +kernel
theorem certified : loans.all (valid f owns inputSize parentSize) = true := by decide +kernel
theorem addresses {s d roots regs} (site : s ∈ loans) (run : Run env f roots ⟨s.pc,d⟩ regs) :
    s.word >>> 26 = 37 ∧ Norito.Native.Flow.target s.pc (Norito.Native.Flow.bits s.word 0 26) 26 = some s.dest ∧
    inputSize s.dest s.reg = s.width ∧ regs s.reg = BitVec.ofInt 64 (roots s.root+s.offset) ∧
    -(d : Int) ≤ Norito.Release.LinkSlotMemory.limit owns ∧
    (if s.root == 31 then -(d : Int) ≤ s.offset ∧ s.offset+s.width ≤ Norito.Release.LinkSlotMemory.limit owns
     else 0 ≤ s.offset ∧ s.offset+s.width ≤ parentSize s.root) :=
  checked initial edges (List.all_eq_true.mp certified _ site) run
theorem savedBytes {s d roots regs top} {a b : Int → BitVec 8}
    (site : s ∈ loans) (run : Run env f roots ⟨s.pc,d⟩ regs)
    (mapped : 0 ≤ roots s.root+s.offset ∧ roots s.root+s.offset < 2^64)
    (effect : ∀ i, roots 31-d ≤ i →
      (i < (regs s.reg).toNat ∨ ((regs s.reg).toNat : Int)+s.width ≤ i) → b i = a i)
    (privateStack : roots 31 + Norito.Release.LinkSlotMemory.limit owns ≤ top-8)
    (separation : s.root ≠ 31 → roots s.root+parentSize s.root ≤ top-8 ∨ top ≤ roots s.root) :
    Norito.Release.LinkSlotMemory.savedBytes a b top :=
  intact initial edges (List.all_eq_true.mp certified _ site) run mapped effect privateStack separation
#print axioms savedBytes
end Calls@0@
