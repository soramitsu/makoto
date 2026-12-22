import LoanRecognizeRelease

/-! Reuse the independently reduced tags of the nested counter and the
actual arithmetic and borrowing receipt proofs for exactly that input. -/
namespace Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize.Issuance
open NativeProof EvidenceReplay Windows CoreJson Sequence.Certificates
open Sequence.Certificates.Link.Combined
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 131072

def first : Stream := ⟨Second.dataOfuda,Second.input⟩
def earlierShape : Shape := ⟨normal .innerLoop,2⟩

theorem header : ledger Second.tree = some Second.manifest := by core_refl

theorem earlierMatch : Matched Second.packet.label first Second.manifest Second.certificates := by
  have h := Second.bound
  refine ⟨h.ofuda,h.core,h.definitions,h.prelude,h.orderedBase,h.goals,h.digests,h.canonical,
    h.claimed,h.bases,?_,?_,?_⟩
  · change (Second.certificates.map (fun c =>
        EvidencePreparation.select EvidenceSource.profile4 c.profile c.prepared)).all allowed = true
    rw [h.selected]
    rfl
  · decide +kernel
  · decide +kernel

theorem earlierInspection :
    inspect Second.packet.label first Second.tree Nested.tree = some earlierShape := by
  apply inspect_iff.mpr
  refine ⟨⟨_,authenticate_iff.mpr
    ⟨Second.ofudaBytes,header,_,readList.mpr Second.bound.parsed,earlierMatch⟩⟩,?_⟩
  change checkTree (Identity.pack Second.dataCore) Nested.tree = some earlierShape
  rw [Second.packed]
  exact Recognize.older

theorem earlierIssued : Released Second.packet.label first earlierShape :=
  issued earlierInspection

theorem earlierComplete :
    Linked Second.packet.label first Second.manifest Second.certificates ∧
    ∀ q, CoreBytes.Projected (Identity.pack first.input.core) Schema.decode q →
      Contracts.Checked q ∧ Verified q earlierShape := by
  have parsed := readList.mpr Second.bound.parsed
  have written := ids parsed earlierMatch
  refine ⟨⟨⟨64,_,Second.ofudaBytes,header⟩,earlierMatch,parsed,written.1,written.2,
    distinct parsed earlierMatch,position parsed earlierMatch⟩,?_⟩
  obtain ⟨_,_,_,all⟩ := earlierIssued.2
  exact fun q projected => ⟨Contracts.all_inputs projected,all _ projected⟩

theorem labelMismatch {label : String} (bad : label ≠ Second.packet.label) :
    read label first = none := by
  apply wrongLabel
  intro accepted
  exact bad (Option.some.inj (accepted.symm.trans Second.bound.ofuda))

end Makoto.S1.Loans.Nested.Borrow.Joint.Combined.Structured.Nested.Canonical.Recognize.Issuance
