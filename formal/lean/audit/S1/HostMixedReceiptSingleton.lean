import HostMixedReceiptOption

/-! A singleton matrix alone says nothing about the original question.
    Require a proof from its actual premises and a replay of the original
    bytes. See crates/kamotsu/src/native_proof/mod.rs, matrices, especially
    Congruence, Bounds and the Contextual interval shortcut. This is an independent
    sufficient test. It does not assert which Rust rewrite established a
    contextual claim, or that all contextual matrices are singletons. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Consequences

open NativeProof EvidenceReplay

def allowed (tag : EvidenceSource.Selector) : Bool :=
  decide (tag = .congruence ∨ tag = .contextual ∨ tag = .bounds)

def route : Regenerate Bool where
  leaf := fun tag proved => if allowed tag && proved then some [[[-1]]] else none
  tree := fun _ _ _ => none
  components := fun _ _ => none
  pruned := fun _ _ => none

def kernel := MixedReceipt.invoke Raw.Full.Goal.Cert.Steps.checker 300000

def replay (raw : Bytes) (g : Ukehi.Claim) : Bool :=
  (EvidenceRead.read raw).any fun c => allowed c.translation &&
    decide (EvidenceReplay.accept EvidenceRead.read EvidenceWire.canonical route kernel c.toExpected
      (prove (dutyOf g)) raw = some ())

theorem selected {yes : Bool} {c : Cert} {ms : List Matrix}
    (h : regen route yes c = some ms) :
    allowed c.translation = true ∧ yes = true ∧ ms = [[[-1]]] := by
  cases tag : EvidenceSource.kind c.translation <;>
    simp only [regen,tag,route,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  case tree => obtain ⟨_,_,_,_,_,_,bad⟩ := h; cases bad
  case pruned => obtain ⟨_,_,_,_,_,_,bad⟩ := h; cases bad
  case components => obtain ⟨_,_,_,_,_,bad,_⟩ := h; cases bad
  case leaf =>
    obtain ⟨_,_,_,_,_,_,ok⟩ := h
    split at ok
    · rename_i guardOk
      exact ⟨(Bool.and_eq_true _ _ |>.mp guardOk).1,(Bool.and_eq_true _ _ |>.mp guardOk).2,
        (Option.some.inj ok).symm⟩
    contradiction

theorem checkedBytes {raw : Bytes} {g : Ukehi.Claim} (ok : replay raw g = true) :
    ∃ c, allowed c.translation = true ∧
      Accepted EvidenceRead.read EvidenceWire.canonical route kernel c.toExpected
        true raw c [[[-1]]] ∧ ∀ (p : Schema.Program) (m : Meaning), @Ukehi.Claim.valid m p g := by
  simp only [replay,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨c,readOk,_,pass⟩ := ok
  obtain ⟨r,ms,success,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ pass
  obtain ⟨tag,proved,rfl⟩ := selected success.regenerated
  have eq : c = r := Option.some.inj (readOk.symm.trans success.decoded)
  subst r
  refine ⟨c,tag,by rw [proved] at success; exact success,?_⟩
  intro p m
  letI : Meaning := m
  exact asDuty.mp (valid proved)

end Receipts.Consequences

#print axioms Receipts.Consequences.selected
#print axioms Receipts.Consequences.checkedBytes
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
