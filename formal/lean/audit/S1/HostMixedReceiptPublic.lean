import HostMixedReceiptSampleReceipts
import HostMixedReceiptNamed
import HostMixedReceiptMisc
import HostMixedReceiptComponents
import HostMixedReceiptBranchChoice
import HostMixedReceiptDigits

/-! Retain the preceding receipt checker. Only an additional success
    needs one of the new routes. The selector is a dispatch hint.
    Each route authenticates the decoded evidence on its own. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Focus
open NativeProof EvidenceReplay

def choose (c : EvidenceReplay.Cert) : Modeled :=
  match c.translation with
  | .contextual => Fields.joined.add Choice.joined
  | .focused => ((Reads.measured.add Named.joined).add Reads.joined).add Digits.joined
  | _ => Misc.joined

def newer : Modeled where
  check p raw g := (EvidenceRead.read raw).any (fun c => (choose c).check p raw g)
  sound := by
    intro p raw g ok m eqs
    obtain ⟨c,_,hit⟩ := (Option.any_eq_true ..).mp ok
    exact (choose c).sound hit m eqs

def combined := classified.add newer

theorem preserved {p : Schema.Program} {raw : Bytes} {g : Ukehi.Claim}
    (hit : classified.run p raw g = true) : combined.run p raw g = true := by
  simp only [combined,Modeled.run,Modeled.add,Bool.or_eq_true] at *
  exact hit.imp_right Or.inl

end Receipts.Focus

#print axioms Receipts.Focus.newer
#print axioms Receipts.Focus.combined
#print axioms Receipts.Focus.preserved
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
