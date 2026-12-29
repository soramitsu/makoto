import HostMixedReceiptSampleExtension

/-! Apply only to canonical focused witnesses. The TLS
    overflows require all their original ordered branch weights. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open Ukehi

namespace Receipts.Reads
open NativeProof EvidenceReplay

def additional (g : Obligation) : Option Obligation :=
  applyTo (Focus.complete (Contextual.norm (Focus.complete g)))

theorem transferred [Meaning] {g h : Obligation} {p : Schema.Program}
    (made : additional g = some h) (valid : h.Valid p) : g.Valid p :=
  Focus.original (Contextual.normalized (Focus.original (sufficient made valid)))

def normalized (g : Obligation) : Obligation :=
  Focus.complete (Contextual.norm (Focus.complete g))

def measured : Modeled where
  check _ raw g := Focus.recorded .focused raw fun ws =>
    Focus.project ws (normalized (dutyOf g))
  sound := by
    intro p raw g hit m _
    letI : Meaning := m
    obtain ⟨_,_,_,_,yes⟩ := Focus.authentic hit
    exact asDuty.mp (Focus.original (Contextual.normalized (Focus.original (Focus.projected yes))))

def replay (raw : Bytes) (g : Obligation) : Bool :=
  Focus.recorded .focused raw fun weights => (additional g).any (Focus.project weights)

theorem replayed {raw : Bytes} {g : Obligation} (yes : replay raw g = true) :
    ∃ c h, EvidenceRead.read raw = some c ∧ c.translation = .focused ∧
      EvidenceWire.canonical c = some raw ∧ additional g = some h ∧
      Focus.project c.weights h = true ∧
      ∀ (p : Schema.Program) (m : Meaning), @Obligation.Valid m p g := by
  obtain ⟨c,read,tag,canonical,hit⟩ := Focus.authentic yes
  obtain ⟨h,made,verified⟩ := (Option.any_eq_true ..).mp hit
  refine ⟨c,h,read,tag,canonical,made,verified,?_⟩
  intro p m
  letI : Meaning := m
  exact transferred made (Focus.projected verified)

def joined : Modeled where
  check _ raw g := replay raw (dutyOf g)
  sound := by
    intro p raw g yes m _
    letI : Meaning := m
    obtain ⟨_,_,_,_,_,_,_,valid⟩ := replayed yes
    exact asDuty.mp (valid p m)

end Receipts.Reads

#print axioms Receipts.Reads.transferred
#print axioms Receipts.Reads.replayed
#print axioms Receipts.Reads.measured
#print axioms Receipts.Reads.joined
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
