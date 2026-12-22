import LoanCallerBorrowSound
import LoanCallerBorrowInstances

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
open Sequence.Certificates.Link.Combined
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

theorem releases : Bound Second.packet.label firstTable.stream earlier ∧
    Bound Third.packet.label latestTable.stream newer := ⟨original run27,original run29⟩

theorem projected {label : String} {p : Schema.Program} {report : Report}
    {gate : Bool} {plan : Plan} {x : Stream} (ok : Bound label x report)
    (bytes : CoreBytes.Projected (Identity.pack x.input.core) Schema.decode p)
    (built : compile p report.shape = some plan) (shape : origin p = some gate) :
    ∀ a, a ∈ claims ++ sourceClaims plan gate → a.proposition := by
  obtain ⟨t,_,_,_,_,_,_,valid⟩ := ok
  have h := (valid p bytes).2
  rw [Option.some.inj (built.symm.trans h.scalar.step.index.plan),
      Option.some.inj (shape.symm.trans h.scalar.source)]
  intro a mem
  rcases List.mem_append.mp mem with hl|hr
  · exact member (originalType.symm ▸ h.arithmetic) a hl
  · exact statementTruth h.scalar a hr

/-- Relate the newly derived propositions to the two original published
inventories. The arbitrary-input reader and its soundness proof do
not use either inventory. -/
theorem published :
    (∀ a, a ∈ borrower27 ++ scalar27 → a.proposition) ∧
    (∀ a, a ∈ borrower29 ++ scalar29 → a.proposition) := by
  rw [← alignment.1, ← alignment.2, ← Caller.alignment.1, ← Caller.alignment.2]
  exact ⟨projected releases.1 direct27 olderPlan (by core_refl),
    projected releases.2 direct29 latestPlan (by core_refl)⟩

#print axioms projected
#print axioms releases
#print axioms published
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
