import LoanLoopsReceiptReturn
import LoanLoopsReceiptMismatch
import LoanLoopsReceiptEarlier
import LoanLoopsReceiptLatest
import LoanRecognizeReleaseControls

/-! The same statement table witnesses the actual outcome, the
authenticated ordered receipts and each reached loop head. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

open Sequence.Certificates.Link.Combined

def Applied (label : String) (t : Index) (items : List Claim) (n : Nat)
    (p : Schema.Program) (r : Report) :=
  items.length = n ∧ t.manifest.rows.length = n ∧ Accepted label t.stream r ∧
    CoreBytes.encode 64 t.doc = some (Identity.pack t.stream.ofuda) ∧
    ledger t.doc = some t.manifest ∧ Indexed label t p r ∧
    Realized t items p r ∧ Returned t items p r

theorem paired :
    Applied Second.packet.label firstTable (borrower27 ++ scalar27) 27 program earlier ∧
    Applied Third.packet.label latestTable (borrower29 ++ scalar29) 29 Release.actual newer ∧
    Contracts.Checked program ∧ Release.Result Release.actual ∧ Recognize.Issuance.Arithmetic := by
  obtain ⟨firstOk,firstRows,firstRun⟩ := released27
  obtain ⟨secondOk,secondRows,secondRun⟩ := released29
  obtain ⟨old,idxOld,execOld⟩ := firstRun program direct27
  obtain ⟨new,idxNew,execNew⟩ := secondRun Release.actual direct29
  exact ⟨⟨count27,by core_refl,firstOk,Second.ofudaBytes,Recognize.Issuance.header,idxOld,
      realize direct27 firstRows execOld,
      exit27 firstRows (by core_refl) idxOld direct27 Recognize.earlier⟩,
    ⟨count29,by core_refl,secondOk,Third.ofudaBytes,Third.readManifest,idxNew,
      realize direct29 secondRows execNew,
      exit29 secondRows (by core_refl) idxNew direct29 Recognize.latest⟩,
    old,new,Recognize.Issuance.arithmetic⟩

#print axioms paired
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
