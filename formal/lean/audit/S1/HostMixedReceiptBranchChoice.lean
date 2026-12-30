import HostMixedReceiptBranchPlan

/-! Require both the semantic certificate for the actual contextual
    claim and the arithmetic witness on the branch projection. A valid
    projection independently gives the original claim for every meaning
    on this program, including the decoded specification model. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Choice

open NativeProof EvidenceReplay

def replay (p : Schema.Program) (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  Focus.recorded .contextual raw (fun ws =>
    decide (ws ≠ [[1]]) && (project p (dutyOf g)).any (Contextual.arithmetic ws)) &&
    Contextual.statement p g

theorem replayed {p : Schema.Program} {g : Ukehi.Claim} {raw : Bytes}
    (ok : replay p raw g = true) :
    ∃ c h, EvidenceRead.read raw = some c ∧ c.translation = .contextual ∧
      EvidenceWire.canonical c = some raw ∧ c.weights ≠ [[1]] ∧
      project p (dutyOf g) = some h ∧ Contextual.arithmetic c.weights h = true ∧
      (∃ m, Raw.Full.Goal.Follows p m) ∧
      (∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g) ∧
      ∀ (m : Meaning), @Ukehi.Claim.valid m p g := by
  obtain ⟨record,independent⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨c,read,tag,canonical,arith⟩ := Focus.authentic record
  obtain ⟨seen,certified⟩ := Contextual.semantic independent
  simp only [Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true] at arith
  obtain ⟨long,h,made,proof⟩ := arith
  refine ⟨c,h,read,tag,canonical,long,made,proof,seen,certified,?_⟩
  intro m
  letI : Meaning := m
  exact asDuty.mp (projected made (Contextual.valid proof))

def joined : Modeled where
  check := replay
  sound := by
    intro p raw g yes
    obtain ⟨_,_,_,_,_,_,_,_,_,_,all⟩ := replayed yes
    exact fun m _ => all m

end Receipts.Choice

#print axioms Receipts.Choice.replayed
#print axioms Receipts.Choice.joined
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
