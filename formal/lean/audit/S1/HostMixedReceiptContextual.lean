import HostMixedReceiptTestsAlias

/-! Check a contextual arithmetic certificate against a source-derived
    projection and independently prove the original statement using
    the specification model. The projection establishes the obligation
    even for other meanings, with no model hypothesis. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Contextual

open HostReserve.VC.Package


open NativeProof EvidenceReplay

def arithmetic (weights : List Weights) (g : Obligation) : Bool :=
  decide (weights ≠ [[1]]) && Focus.project weights (norm g)

def replay (p : Schema.Program) (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  Focus.recorded .contextual raw (fun ws => arithmetic ws (dutyOf g)) && statement p g

theorem valid [Meaning] {p : Schema.Program} {g : Obligation} {weights : List Weights}
    (ok : arithmetic weights g = true) : g.Valid p :=
  normalized (Focus.projected ((Bool.and_eq_true _ _).mp ok).2)

theorem replayed {p : Schema.Program} {g : Ukehi.Claim} {raw : Bytes}
    (ok : replay p raw g = true) :
    ∃ c, EvidenceRead.read raw = some c ∧ c.translation = .contextual ∧
      EvidenceWire.canonical c = some raw ∧ c.weights ≠ [[1]] ∧
      Focus.project c.weights (norm (dutyOf g)) = true ∧
      (∃ m, Raw.Full.Goal.Follows p m) ∧
      (∀ m, Raw.Full.Goal.Follows p m → @Ukehi.Claim.valid m p g) ∧
      ∀ (q : Schema.Program) (m : Meaning), @Ukehi.Claim.valid m q g := by
  obtain ⟨record,independent⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨c,read,tag,canonical,arith⟩ := Focus.authentic record
  obtain ⟨seen,certified⟩ := semantic independent
  have accepted := (Bool.and_eq_true _ _).mp arith
  refine ⟨c,read,tag,canonical,of_decide_eq_true accepted.1,accepted.2,seen,certified,?_⟩
  intro q m
  letI : Meaning := m
  exact asDuty.mp (valid arith)

def joined : Modeled where
  check := replay
  sound := by
    intro p raw g yes
    obtain ⟨_,_,_,_,_,_,_,_,all⟩ := replayed yes
    exact fun m _ => all p m

end Receipts.Contextual

#print axioms Receipts.Contextual.valid
#print axioms Receipts.Contextual.replayed
#print axioms Receipts.Contextual.joined
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
