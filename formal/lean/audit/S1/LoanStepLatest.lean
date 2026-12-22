import LoanStepReader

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

theorem run29 : inspect Third.packet.label latestTable.stream Third.tree Release.tree =
    some newer := by
  apply Step.inspect_iff.mpr
  refine ⟨newCheck,Third.manifest,Release.actual,fromLatest,Third.readManifest,
    Release.received,latestPlan,?_,?_,?_,?_,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · core_refl
  · core_refl
  · exact Release.declared_step
  · decide +kernel
  · core_refl
  · core_refl
  · decide +kernel
  · core_refl
  · core_refl
  · decide +kernel

#print axioms run29
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Step
