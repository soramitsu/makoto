import HostMixedReceiptQuotient
import HostMixedReceiptPorts

/-! The original statement and the reconstructed arithmetic question
    must both hold. The semantic proof uses decoded equations. The
    latter question is certified by replaying all original weights
    with the embedded checker, in the recorded branch order. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Expansion
open NativeProof EvidenceReplay

def weighted (tag : EvidenceSource.Selector) (raw : Bytes)
    (h : Option Obligation) : Bool :=
  Focus.recorded tag raw fun ws =>
    ws.any (fun w => decide (1 < w.length)) && h.any (Focus.project ws)

theorem replayed [Meaning] {tag : EvidenceSource.Selector} {raw : Bytes}
    {h : Option Obligation} (p : Schema.Program) (ok : weighted tag raw h = true) :
    ∃ c projected, EvidenceRead.read raw = some c ∧ c.translation = tag ∧
      EvidenceWire.canonical c = some raw ∧ h = some projected ∧
      Focus.project c.weights projected = true ∧ projected.Valid p := by
  obtain ⟨c,read,found,canonical,yes⟩ := Focus.authentic ok
  obtain ⟨projected,atGoal,pass⟩ := (Option.any_eq_true ..).mp ((Bool.and_eq_true ..).mp yes).2
  exact ⟨c,projected,read,found,canonical,atGoal,pass,Focus.projected pass⟩

def multiple : Modeled where
  check p raw g := (EvidenceRead.read raw).any fun c =>
    let q := dutyOf g
    (decide (c.translation = .expanded) && expanded p q &&
      weighted .expanded raw (lower p q)) ||
    (decide (c.translation = .computed) && computed p q &&
      weighted .computed raw (PortComparison.lower q))
  sound := by
    intro p raw g ok m eqs
    letI : Meaning := m
    simp only [Option.any_eq_true,Bool.or_eq_true,Bool.and_eq_true] at ok
    obtain ⟨_,_,⟨⟨_,yes⟩,_⟩ | ⟨⟨_,yes⟩,_⟩⟩ := ok
    · exact asDuty.mp (expandedValid eqs yes)
    exact asDuty.mp (computedValid eqs yes)

def all : Modeled := joined.add multiple

end Receipts.Expansion

#print axioms Receipts.Expansion.replayed
#print axioms Receipts.Expansion.multiple
#print axioms Receipts.Expansion.all
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
