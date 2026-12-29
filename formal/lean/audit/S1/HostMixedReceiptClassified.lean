import HostMixedReceiptContextual
import HostMixedReceiptSelected
import HostMixedReceiptTail

/-! Use the original ordered weights on alias-rewritten arithmetic.
    Include tree and definition-based claims with their own conditions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Focus
open NativeProof EvidenceReplay

def replay (raw : Bytes) (g : Obligation) : Bool :=
  recorded .focused raw fun weights => project weights (prepare g) ||
    project weights (focus (Contextual.norm (focus g)))

theorem proven [Meaning] {raw : Bytes} {g : Obligation} {p : Schema.Program}
    (yes : replay raw g = true) : g.Valid p := by
  obtain ⟨_,_,_,_,pass⟩ := authentic yes
  rcases (Bool.or_eq_true _ _).mp pass with direct | tests
  · exact prepared (projected direct)
  exact restore (Contextual.normalized (restore (projected tests)))

def ordered : Modeled where
  check _ raw g := replay raw (dutyOf g)
  sound := by
    intro p raw g hit m _
    letI : Meaning := m
    exact asDuty.mp (proven hit)

def classified : Modeled :=
  (((Grounded.joined.add Expansion.all).add Visit.joined).add Contextual.joined).add ordered

end Receipts.Focus

#print axioms Receipts.Focus.proven
#print axioms Receipts.Focus.ordered
#print axioms Receipts.Focus.classified
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
