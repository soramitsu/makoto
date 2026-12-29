import HostMixedReceiptFillWindow

/-! An arithmetic projection alone never justifies a statement.
    Check the original decoded service or package rule separately,
    including model existence. Keep every ordered vector in replay. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Subgoals
open NativeProof EvidenceReplay

def select (g : Obligation) : Option Obligation :=
  codec g <|> pair g <|> fill g <|> saved g <|> interval g

def replay (p : Schema.Program) (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  Focus.recorded .contextual raw (fun ws =>
    decide (ws ≠ [[1]]) && (select (dutyOf g)).any (Focus.project ws)) &&
    Contextual.statement p g

theorem checked {p : Schema.Program} {g : Ukehi.Claim} {raw : Bytes}
    (ok : replay p raw g = true) :
    ∃ c h, EvidenceRead.read raw = some c ∧ c.translation = .contextual ∧
      EvidenceWire.canonical c = some raw ∧ select (dutyOf g) = some h ∧
      Focus.project c.weights h = true ∧ (∀ m : Meaning, @Obligation.Valid m p h) ∧
      (∃ m, Raw.Full.Goal.Follows p m) ∧
      ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g := by
  obtain ⟨hit,proof⟩ := (Bool.and_eq_true ..).mp ok
  obtain ⟨c,read,tag,bytes,ok⟩ := Focus.authentic hit
  obtain ⟨h,made,pass⟩ := (Option.any_eq_true ..).mp ((Bool.and_eq_true ..).mp ok).2
  refine ⟨c,h,read,tag,bytes,made,pass,?_,Contextual.semantic proof⟩
  intro m
  letI : Meaning := m
  exact Focus.projected pass

def joined : Modeled where
  check := replay
  sound := by
    intro p raw g ok
    obtain ⟨_,_,_,_,_,_,_,_,_,semantic⟩ := checked ok
    exact semantic

end Receipts.Subgoals

#print axioms Receipts.Subgoals.checked
#print axioms Receipts.Subgoals.joined
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
