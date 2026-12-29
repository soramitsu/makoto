import HostMixedReceiptTransferRows

/-! Dispatch by the equations of the decoded program and the original
    claim and premises. For non-singleton contextual evidence require
    both the original semantic proof and a checked arithmetic projection
    with the recorded weights. The package reader binds every row identity. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.ContextPlan
open NativeProof EvidenceReplay HostReserve.VC.Package

def select (p : Schema.Program) (g : Obligation) : Option Obligation :=
  if DivRem.recognized p then remainder g
  else if Ledger.recognized p then sumProjection g <|> transfer g
  else none

theorem selected [m : Meaning] {p : Schema.Program} {g h : Obligation}
    (eqs : Raw.Full.Goal.Follows p m) (made : select p g = some h) : g.Valid p := by
  unfold select at made
  split at made
  · exact remainderValid eqs ‹_› made
  split at made
  · cases verdict : sumProjection g with
    | some row => exact sumValid eqs ‹_› verdict
    | none =>
      rw [verdict] at made
      exact transferValid eqs ‹_› made
  contradiction

abbrev Plan := Schema.Program → Obligation → Option Obligation

def replay (project : Plan) (p : Schema.Program) (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  (EvidenceRead.read raw).any fun c =>
    decide (c.translation = .contextual ∧ c.prepared = false ∧ c.weights ≠ [[1]]) &&
    decide (EvidenceWire.canonical c = some raw) &&
    (project p (dutyOf g)).any (Focus.project c.weights) &&
    Contextual.statement p g

theorem checked {project : Plan} {p : Schema.Program} {g : Ukehi.Claim} {raw : Bytes}
    (ok : replay project p raw g = true) :
    ∃ c h, EvidenceRead.read raw = some c ∧ c.translation = .contextual ∧ c.prepared = false ∧
      c.weights ≠ [[1]] ∧ EvidenceWire.canonical c = some raw ∧ project p (dutyOf g) = some h ∧
      Focus.project c.weights h = true ∧ (∃ m, Raw.Full.Goal.Follows p m) ∧
      (∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g) ∧
      (∀ m, @Obligation.Valid m p h) := by
  simp only [replay,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨c,read,⟨⟨⟨tag,prep,many⟩,canonical⟩,h,made,pass⟩,yes⟩ := ok
  obtain ⟨model,semantic⟩ := Contextual.semantic yes
  refine ⟨c,h,read,tag,prep,many,canonical,made,pass,model,semantic,?_⟩
  intro m
  letI : Meaning := m
  exact Focus.projected pass

def attach (project : Plan)
    (original : ∀ [m : Meaning] {p : Schema.Program} {g h : Obligation},
      Raw.Full.Goal.Follows p m → project p g = some h → g.Valid p) : Modeled where
  check := replay project
  sound := by
    intro p raw g ok m eqs
    letI : Meaning := m
    obtain ⟨_,_,_,_,_,_,_,made,_⟩ := checked ok
    exact asDuty.mp (original eqs made)

def joined := attach select selected

end Receipts.ContextPlan

#print axioms Receipts.ContextPlan.selected
#print axioms Receipts.ContextPlan.checked
#print axioms Receipts.ContextPlan.attach
#print axioms Receipts.ContextPlan.joined
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
