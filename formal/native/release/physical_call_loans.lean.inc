import PhysicalReturns
import AllCallLoans

namespace Norito.Release.PhysicalCallLoans
open Norito.Native.Flow Norito.Release.LinkRegister Norito.Release.CallFrames
open Norito.Release.PhysicalReturns Norito.Release.SlotCallLoans
open Norito.Release.SlotArguments Norito.Release.LinkSlotMemory

/-- Lift the callee's byte-memory contract through the caller's proved ABI loan origins. -/
def Contract (a : Entry LinkCandidate.env) (f : Body) (owns : Bool) (inputs : Nat → Nat → Nat)
    (parentSize : Nat → Nat) (loans : List Loan) := ∀ {st next : PhysicalReturns.State}
    {site : Loan} {roots : Roots} {d : Nat} {es : List Event} {e : Event} {top : Int},
    ∀ (_ : site ∈ loans) (_ : SlotArguments.Run LinkCandidate.env f roots ⟨site.pc,d⟩ st.reg)
    (_ : eval LinkCandidate.env a.f.start a.f.finish site.word ⟨site.pc,d⟩ = some es)
    (_ : e ∈ es)
    (_ : ∀ s ∈ loans, s.pc = site.pc →
      0 ≤ roots s.root+s.offset ∧ roots s.root+s.offset < 2^64)
    (_ : roots 31 + limit owns ≤ top-8)
    (_ : ∀ r, r ≠ 31 → roots r+parentSize r ≤ top-8 ∨ top ≤ roots r)
    (_ : ∀ p : W, roots 31-d ≤ (p.toNat : Int) →
       (∀ r : Fin 32, 0 < inputs site.dest r → (p.toNat : Int) < (st.reg r).toNat ∨
          ((st.reg r).toNat : Int)+inputs site.dest r ≤ p.toNat) → next.mem p = st.mem p),
    Observed a top ⟨site.pc,d⟩ st e next

theorem observed {a : Entry LinkCandidate.env} {f : Body} {loans : List Loan}
    (first : entryOK f = true) (localCheck : f.code.all (localOK LinkCandidate.env f) = true)
    (checks : loans.all (valid f owns inputs parentSize) = true)
    (full : loans.all (SlotCallJoint.complete inputs loans) = true) (code : a.f.code = f.code) :
    Contract a f owns inputs parentSize loans := by
  intro st next site roots d es e top member run edgeSet edge mapped privateStack separation effect
  have cert := List.all_eq_true.mp checks _ member
  have words : (site.pc,site.word) ∈ f.code ∧ site.word >>> 26 = 37 := by
    unfold valid at cert
    simp only [Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,decide_eq_true_eq] at cert
    exact ⟨cert.1.1.1.1.1.1.1, cert.1.1.1.1.1.1.2⟩
  apply Observed.call (code ▸ words.1) (by simp [LinkRegister.decode,words.2]) edgeSet edge
  intro _
  apply SlotCallJoint.intact first localCheck checks (List.all_eq_true.mp full _ member) member run
    mapped privateStack separation
  intro i stack outside
  by_cases inMem : 0 ≤ i ∧ i < 2^64
  · simp only [GuardSha.machineMemory,if_pos inMem]
    have idx : ((BitVec.ofInt 64 i).toNat : Int) = i := by
      rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt inMem.1 (by simpa using inMem.2)]
      exact Int.toNat_of_nonneg inMem.1
    apply effect
    · rwa [idx]
    · rwa [idx]
  · simp only [GuardSha.machineMemory,if_neg inMem]

open Lean in
run_cmd do
  for ax in ← collectAxioms ``observed do
    unless #[`propext,`Classical.choice,`Quot.sound].contains ax do throwError "unexpected axiom {ax}"
end Norito.Release.PhysicalCallLoans
