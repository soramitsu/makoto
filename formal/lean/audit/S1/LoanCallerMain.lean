import LoanCallerMainReader

namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower.Main
open Sequence.Certificates.Link.Combined
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Makoto.S1.Bridge.LoanGoals.LoanWeights
open Makoto.S1.CoreVC.Native
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 40000000

def atNested : Location := (⟨0,1429,1441⟩,⟨0,1440,1441⟩)
def atGrouped : Location := (⟨0,1577,1589⟩,⟨0,1588,1589⟩)

theorem run27 : inspect Second.packet.label firstTable.stream Second.tree Nested.tree =
    some (earlier,atNested) := by
  apply Main.inspect_iff.mpr
  exact ⟨Borrower.run27,program,Nested.decoded,by core_refl⟩

theorem run29 : inspect Third.packet.label latestTable.stream Third.tree Release.tree =
    some (newer,atGrouped) := by
  apply Main.inspect_iff.mpr
  exact ⟨Borrower.run29,Release.actual,Release.received,by core_refl⟩

theorem releases :
    Bound Second.packet.label firstTable.stream earlier atNested ∧
    Bound Third.packet.label latestTable.stream newer atGrouped :=
  ⟨original run27,original run29⟩

theorem applications : EmptyMain program atNested ∧ EmptyMain Release.actual atGrouped := by
  obtain ⟨_,_,earlierValid⟩ := releases.1.2
  obtain ⟨_,_,latestValid⟩ := releases.2.2
  exact ⟨(earlierValid program direct27).2,(latestValid Release.actual direct29).2⟩

#print axioms run27
#print axioms run29
#print axioms releases
#print axioms applications
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower.Main
