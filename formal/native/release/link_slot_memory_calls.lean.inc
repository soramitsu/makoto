import SlotArguments
namespace Norito.Release.SlotCallLoans
open Norito.Native.Flow Norito.Release.LinkSlotMemory Norito.Release.SlotArguments

structure Loan where
  pc : Nat
  word : Nat
  dest : Nat
  reg : Nat
  width : Nat
  root : Nat
  offset : Int
  deriving DecidableEq, Repr

def valid (f : Body) (owns : Bool) (inputs : Nat → Nat → Nat) (parentSize : Nat → Nat) (s : Loan) :=
  f.code.contains (s.pc,s.word) && s.word >>> 26 == 37 &&
  target s.pc (bits s.word 0 26) 26 == some s.dest && 0 < s.width && inputs s.dest s.reg == s.width &&
  (f.facts s.pc).contains ⟨s.reg,s.root,s.offset⟩ &&
  decide (-(f.depth s.pc : Int) ≤ limit owns) &&
  (if s.root == 31 then decide (-(f.depth s.pc : Int) ≤ s.offset ∧ s.offset+s.width ≤ limit owns)
   else decide (0 ≤ s.offset ∧ s.offset+s.width ≤ parentSize s.root))

theorem checked {e f owns inputs parentSize s d roots regs}
    (first : entryOK f = true) (edges : f.code.all (localOK e f) = true)
    (cert : valid f owns inputs parentSize s = true) (run : Run e f roots ⟨s.pc,d⟩ regs) :
    s.word >>> 26 = 37 ∧ target s.pc (bits s.word 0 26) 26 = some s.dest ∧
    inputs s.dest s.reg = s.width ∧ regs s.reg = BitVec.ofInt 64 (roots s.root+s.offset) ∧
    -(d : Int) ≤ limit owns ∧
    (if s.root == 31 then -(d : Int) ≤ s.offset ∧ s.offset+s.width ≤ limit owns
     else 0 ≤ s.offset ∧ s.offset+s.width ≤ parentSize s.root) := by
  have h := invariant first edges run
  unfold valid at cert
  simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨⟨⟨⟨⟨_,bl⟩,dest⟩,_⟩,extent⟩,known⟩,depth⟩,inside⟩ := cert
  refine ⟨bl,dest,extent,h.2 _ known,?_,?_⟩
  · simpa [h.1] using depth
  · split at inside <;> rename_i b <;> simpa [b,h.1] using inside

/-- Isolate writes to the child's private stack and this particular decoded argument loan.
    A callee writing multiple loans needs this bound for each of its writable ranges. -/
theorem intact {e f owns inputs parentSize s d roots regs top} {a b : Int → α}
    (first : entryOK f = true) (edges : f.code.all (localOK e f) = true)
    (cert : valid f owns inputs parentSize s = true) (run : Run e f roots ⟨s.pc,d⟩ regs)
    (mapped : 0 ≤ roots s.root+s.offset ∧ roots s.root+s.offset < 2^64)
    (effect : ∀ i, roots 31-d ≤ i →
      (i < (regs s.reg).toNat ∨ ((regs s.reg).toNat : Int)+s.width ≤ i) → b i = a i)
    (privateStack : roots 31 + limit owns ≤ top-8)
    (separation : s.root ≠ 31 → roots s.root+parentSize s.root ≤ top-8 ∨ top ≤ roots s.root) :
    savedBytes a b top := by
  obtain ⟨_,_,_,reg,depth,scope⟩ := checked first edges cert run
  have addr : ((regs s.reg).toNat : Int) = roots s.root+s.offset := by
    rw [reg,BitVec.toNat_ofInt,Int.emod_eq_of_lt mapped.1 (by simpa using mapped.2)]
    exact Int.toNat_of_nonneg mapped.1
  rw [addr] at effect
  apply callPreserves effect (by omega)
  by_cases priv : s.root = 31
  · simp [priv] at scope
    rw [priv]
    left; omega
  · simp [priv] at scope
    have away := separation priv
    omega

end Norito.Release.SlotCallLoans
