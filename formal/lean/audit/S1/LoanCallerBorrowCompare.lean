import LoanCallerBorrowSyntax
import LoanCallerBorrowSource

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

theorem exactEarlier : Exact program := by unfold Exact; core_refl
theorem exactLater : Exact Release.actual := by unfold Exact; core_refl

theorem alignment : claims = borrower27 ∧ claims = borrower29 := by
  constructor <;> core_refl

#print axioms exactEarlier
#print axioms exactLater
#print axioms alignment
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt.Caller.Borrower
