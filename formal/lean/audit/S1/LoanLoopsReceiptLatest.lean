import LoanLoopsReceiptClaims29
import LoanRecognizeReleaseLatest
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
open Control Steps Contracts Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

open Sequence.Certificates.Link.Combined

def fromLatest : Plan := (compile Release.actual LoopCheck.second).getD ⟨[],0,0,0,0,0⟩
theorem latestPlan : compile Release.actual LoopCheck.second = some fromLatest := by core_refl
theorem latestAlignment : Aligned Third.tree Third.manifest newer fromLatest := by
  refine ⟨?_,?_,?_⟩ <;> core_refl

theorem newCheck : inspect Third.packet.label Recognize.Issuance.second Third.tree Release.tree =
    some newer := by
  have auth : authenticate Third.packet.label Recognize.Issuance.second Third.tree = some Third.manifest := authenticate_iff.mpr
    ⟨Third.ofudaBytes,Third.readManifest,_,readList.mpr Third.decoded,latestMatch⟩
  apply Receipt.inspect_iff.mpr
  exact ⟨Third.manifest,Release.actual,fromLatest,auth,
    by change LoopCheck.checkTree (Identity.pack Third.dataCore) Release.tree = some newer
       rw [Third.packed]
       exact LoopCheck.new_ok,
    Release.received,latestPlan,latestAlignment⟩


def latestTable : Index :=
  ⟨Third.tree,Recognize.Issuance.second,Third.manifest,Third.certificates,fromLatest⟩

theorem texts29 :
    latestTable.stream.input.statements = (borrower29 ++ scalar29).map Claim.pair := by core_refl

theorem direct29 : CoreBytes.Projected (Identity.pack latestTable.stream.input.core) Schema.decode Release.actual := by
  change CoreBytes.Projected (Identity.pack Third.dataCore) Schema.decode Release.actual
  rw [Third.packed]
  exact Release.projected

theorem index29 : Indexed Third.packet.label latestTable Release.actual newer :=
  ⟨latestComplete.1,latestPlan,latestAlignment⟩

theorem written29 : Recorded latestTable (borrower29 ++ scalar29) :=
  record index29 texts29 Recognize.Issuance.statements

theorem released29 :
    Accepted Third.packet.label latestTable.stream newer ∧
    Recorded latestTable (borrower29 ++ scalar29) ∧
    ∀ q, CoreBytes.Projected (Identity.pack latestTable.stream.input.core) Schema.decode q →
      Release.Result q ∧ Indexed Third.packet.label latestTable q newer ∧
        Execution latestTable q newer := by
  refine ⟨Receipt.checked newCheck,written29,?_⟩
  intro q same
  cases direct29.unique same
  have loops : LoopCheck.Sound Release.actual newer :=
    LoopCheck.sound (verify_iff.mpr ⟨Recognize.latest,read_newer⟩)
  exact ⟨(latestComplete.2 Release.actual direct29).1,index29,history index29 loops⟩

#print axioms texts29
#print axioms written29
#print axioms released29
end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.LoopCheck.Receipt
