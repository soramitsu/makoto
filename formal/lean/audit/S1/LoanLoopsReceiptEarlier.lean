import LoanLoopsReceiptClaims27
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

open Sequence.Certificates.Link.Combined

def fromEarlier : Plan := (compile program LoopCheck.first).getD ⟨[],0,0,0,0,0⟩
theorem olderPlan : compile program LoopCheck.first = some fromEarlier := by core_refl
theorem olderAlignment : Aligned Second.tree Second.manifest earlier fromEarlier := by
  refine ⟨?_,?_,?_⟩ <;> core_refl

theorem oldCheck : inspect Second.packet.label Recognize.Issuance.first Second.tree Nested.tree =
    some earlier := by
  have auth : authenticate Second.packet.label Recognize.Issuance.first Second.tree = some Second.manifest := authenticate_iff.mpr
    ⟨Second.ofudaBytes,Recognize.Issuance.header,_,readList.mpr Second.bound.parsed,earlierMatch⟩
  apply Receipt.inspect_iff.mpr
  exact ⟨Second.manifest,program,fromEarlier,auth,
    by change LoopCheck.checkTree (Identity.pack Second.dataCore) Nested.tree = some earlier
       rw [Second.packed]
       exact LoopCheck.old_ok,
    Nested.decoded,olderPlan,olderAlignment⟩


def firstTable : Index :=
  ⟨Second.tree,Recognize.Issuance.first,Second.manifest,Second.certificates,fromEarlier⟩

theorem texts27 :
    firstTable.stream.input.statements = (borrower27 ++ scalar27).map Claim.pair := by core_refl

theorem direct27 : CoreBytes.Projected (Identity.pack firstTable.stream.input.core) Schema.decode program := by
  change CoreBytes.Projected (Identity.pack Second.dataCore) Schema.decode program
  rw [Second.packed]
  exact Nested.projection

theorem index27 : Indexed Second.packet.label firstTable program earlier :=
  ⟨earlierComplete.1,olderPlan,olderAlignment⟩

theorem written27 : Recorded firstTable (borrower27 ++ scalar27) :=
  record index27 texts27 (earlierComplete.2 program direct27).1.original

theorem released27 :
    Accepted Second.packet.label firstTable.stream earlier ∧
    Recorded firstTable (borrower27 ++ scalar27) ∧
    ∀ q, CoreBytes.Projected (Identity.pack firstTable.stream.input.core) Schema.decode q →
      Contracts.Checked q ∧ Indexed Second.packet.label firstTable q earlier ∧
        Execution firstTable q earlier := by
  refine ⟨Receipt.checked oldCheck,written27,?_⟩
  intro q same
  cases direct27.unique same
  have loops : LoopCheck.Sound program earlier :=
    LoopCheck.sound (verify_iff.mpr ⟨Recognize.earlier,read_earlier⟩)
  exact ⟨(earlierComplete.2 program direct27).1,index27,history index27 loops⟩

#print axioms texts27
#print axioms written27
#print axioms released27
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
