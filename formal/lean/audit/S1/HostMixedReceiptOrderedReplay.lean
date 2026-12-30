import HostMixedReceiptOrderedPlan

/-! Check the original contextual witness against the projected
    ordered-read goal. The declared sorted relation is needed for
    the source conclusion. The projected arithmetic claim itself is
    valid in every interpretation, with no equation hypothesis. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.OrderedReads

open NativeProof EvidenceReplay

def replay (p : Schema.Program) (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  Focus.recorded .contextual raw (fun ws =>
    decide (ws ≠ [[1]]) && (project p (dutyOf g)).any (Focus.project ws)) &&
    Contextual.statement p g

theorem replayed {p : Schema.Program} {g : Ukehi.Claim} {raw : Bytes}
    (ok : replay p raw g = true) :
    ∃ c h, EvidenceRead.read raw = some c ∧ c.translation = .contextual ∧
      EvidenceWire.canonical c = some raw ∧ c.weights ≠ [[1]] ∧
      project p (dutyOf g) = some h ∧ Focus.project c.weights h = true ∧
      (∀ (q : Schema.Program) (m : Meaning), @Obligation.Valid m q h) ∧
      (∃ m, Raw.Full.Goal.Follows p m) ∧
      ∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g := by
  obtain ⟨record,independent⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨c,read,tag,canonical,arith⟩ := Focus.authentic record
  simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at arith
  obtain ⟨long,h,made,proof⟩ := arith
  refine ⟨c,h,read,tag,canonical,long,made,proof,?_,(Contextual.semantic independent).1,?_⟩
  · intro q m
    letI : Meaning := m
    exact Focus.projected proof
  intro m equations
  letI : Meaning := m
  exact asDuty.mp (projected equations made (Focus.projected proof))

def joined : Modeled where
  check := replay
  sound := by
    intro p raw g yes
    obtain ⟨_,_,_,_,_,_,_,_,_,_,all⟩ := replayed yes
    exact all

end Receipts.OrderedReads

#print axioms Receipts.OrderedReads.replayed
#print axioms Receipts.OrderedReads.joined
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
