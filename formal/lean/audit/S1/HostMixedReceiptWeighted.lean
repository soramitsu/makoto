import HostMixedReceiptPriority

/-! Reconstruct every branch of a projected arithmetic question.
    Authenticate the supplied selector and canonical bytes, consume
    the original weights in order and run the same matrix checker.
    The package layer still has to match the recorded row identity. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Focus
open NativeProof EvidenceReplay

def verifyRows (weights : List Weights) (h : Obligation) : Bool :=
  (Raw.Full.Goal.Cert.question id (fun _ => true) 32 h).any fun q =>
    (MixedGoal.prepareSource q.decls q.claim q.premises 32 .disabled
      (Order.hints (h.binders.length+1) weights) 16384).any fun pair =>
      MixedReceipt.check Raw.Full.Goal.Cert.Steps.checker 300000 pair.1 pair.2 weights

theorem fromRows [Meaning] {p : Schema.Program} {weights : List Weights} {g : Obligation}
    (ok : verifyRows weights g = true) : g.Valid p := by
  simp only [verifyRows,Option.any_eq_true,Prod.exists] at ok
  obtain ⟨q,read,w,rows,made,pass⟩ := ok
  apply Raw.Full.Goal.Cert.transfers read
  intro rho typed hyps
  exact MixedReceipt.checked_source _ _ _ _ _ _ _ w rows made _ _ _ pass rho typed hyps

def project (weights : List Weights) (g : Obligation) : Bool :=
  (Order.ranked g).any (verifyRows weights)

theorem projected [Meaning] {p : Schema.Program} {weights : List Weights} {g : Obligation}
    (yes : project weights g = true) : g.Valid p := by
  simp only [project,Option.any_eq_true] at yes
  obtain ⟨_,made,pass⟩ := yes
  exact Order.transferred made (fromRows pass)

def recorded (tag : EvidenceSource.Selector) (raw : Bytes) (f : List Weights → Bool) :=
  (EvidenceRead.read raw).any fun c =>
    decide (c.translation = tag) && decide (EvidenceWire.canonical c = some raw) && f c.weights

theorem authentic {tag : EvidenceSource.Selector} {raw : Bytes} {f : List Weights → Bool}
    (yes : recorded tag raw f = true) :
    ∃ c, EvidenceRead.read raw = some c ∧ c.translation = tag ∧
      EvidenceWire.canonical c = some raw ∧ f c.weights = true := by
  simpa only [recorded,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using yes

end Receipts.Focus

#print axioms Receipts.Focus.fromRows
#print axioms Receipts.Focus.projected
#print axioms Receipts.Focus.authentic
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
