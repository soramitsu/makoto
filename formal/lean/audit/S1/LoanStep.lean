import LoanStepBytes
import LoanStepEarlier
import LoanStepLatest

/-! Both actual tables pass the same checker. The independently
printed matrix equals every observed production row in order. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Step
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
open Lengths.SourceValues (Octet ValidPair)
open MakotoPkg.m_main (T_Pair)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000


open Sequence.Certificates.Link.Combined

theorem matrices27 :
    matrices .overflow = observed26 ∧ matrices .result = observed27 ∧
    sent .overflow = sent26 ∧ sent .result = sent27 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem matrices29 :
    matrices .overflow = Released.observed28 ∧ matrices .result = Released.observed29 ∧
    sent .overflow = Released.sent28 ∧ sent .result = Released.sent29 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem releases :
    Bound Second.packet.label firstTable.stream earlier ∧
    Bound Third.packet.label latestTable.stream newer ∧
    matrices .overflow = observed26 ∧ matrices .result = observed27 ∧
    matrices .overflow = Released.observed28 ∧ matrices .result = Released.observed29 :=
  ⟨Step.original run27,Step.original run29,matrices27.1,matrices27.2.1,matrices29.1,matrices29.2.1⟩

#print axioms matrices27
#print axioms matrices29
#print axioms releases
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Step
