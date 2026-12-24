import LoanCallerBorrowCompare
import LoanCallerBorrowEarlier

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

theorem run27 : inspect Second.packet.label firstTable.stream Second.tree Nested.tree =
    some earlier := by
  apply Borrower.inspect_iff.mpr
  refine ⟨earlierScalar,program,Second.certificates,Second.identities,Second.files,
    Nested.decoded,readList.mpr Second.decoded,?_,?_,exactEarlier,?_,Second.issued⟩
  · core_refl
  · core_refl
  · core_refl

theorem run29 : inspect Third.packet.label latestTable.stream Third.tree Release.tree =
    some newer := by
  apply Borrower.inspect_iff.mpr
  refine ⟨Caller.run29,Release.actual,Third.certificates,Third.identities,Third.files,
    Release.received,readList.mpr Third.decoded,?_,?_,exactLater,?_,Third.issued⟩
  · core_refl
  · core_refl
  · core_refl

#print axioms run27
#print axioms run29
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
