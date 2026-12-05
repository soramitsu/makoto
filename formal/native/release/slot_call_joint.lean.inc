import SlotCallLoans
import Lean

namespace Norito.Release.SlotCallJoint
open Norito.Release.LinkSlotMemory Norito.Release.SlotArguments Norito.Release.SlotCallLoans

/-- Check every register-sized argument, including the indirect result register X8. -/
def complete (inputs : Nat → Nat → Nat) (loans : List Loan) (site : Loan) :=
  (List.range 32).all fun r => inputs site.dest r == 0 ||
    loans.any (fun s => s.pc == site.pc && s.dest == site.dest && s.reg == r)

/-- The callee can write its private stack and all its fixed-size arguments in the same call. -/
theorem intact {f : Body} {site : Loan} {loans : List Loan} {a b : Int → α}
    (first : entryOK f = true) (edges : f.code.all (localOK e f) = true)
    (valid : loans.all (valid f owns inputs parentSize) = true)
    (covers : complete inputs loans site = true) (member : site ∈ loans)
    (run : Run e f roots ⟨site.pc,d⟩ regs)
    (mapped : ∀ s ∈ loans, s.pc = site.pc →
        0 ≤ roots s.root+s.offset ∧ roots s.root+s.offset < 2^64)
    (privateStack : roots 31 + limit owns ≤ top-8)
    (separation : ∀ r, r ≠ 31 → roots r+parentSize r ≤ top-8 ∨ top ≤ roots r)
    (effect : ∀ i, roots 31-d ≤ i →
        (∀ r : Fin 32, 0 < inputs site.dest r →
          i < (regs r).toNat ∨ ((regs r).toNat : Int)+inputs site.dest r ≤ i) → b i = a i) :
    savedBytes a b top := by
  obtain ⟨_,_,_,_,depth,_⟩ := checked first edges (List.all_eq_true.mp valid site member) run
  intro i lo hi
  apply effect i (by omega)
  intro r positive
  have rc := List.all_eq_true.mp covers r.val (List.mem_range.mpr r.isLt)
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at rc
  obtain ⟨s,mem,⟨⟨pc,dest⟩,reg⟩⟩ := rc.resolve_left (by omega)
  obtain ⟨_,_,width,addr,_,scope⟩ :=
    checked first edges (List.all_eq_true.mp valid s mem) (pc.symm ▸ run)
  obtain ⟨nonneg,small⟩ := mapped s mem pc
  have absolute : ((regs s.reg).toNat : Int) = roots s.root+s.offset := by
    rw [addr,BitVec.toNat_ofInt,Int.emod_eq_of_lt nonneg (by simpa using small)]
    exact Int.toNat_of_nonneg nonneg
  rw [←reg,←dest,width,absolute]
  by_cases stack : s.root = 31
  · simp [stack] at scope
    rw [stack]
    right; omega
  · simp [stack] at scope
    have away := separation s.root stack
    omega

open Lean in
run_cmd do
  for ax in ← collectAxioms ``intact do
    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end Norito.Release.SlotCallJoint
