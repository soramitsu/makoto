import HostMixedReceiptEquations
import HostMixedReceiptWeighted

/-! For expanded and computed singleton certificates, regenerate the
    contradiction branch only after proving the original question under
    the decoded equations. Pass its original weights to the embedded
    arithmetic checker. Keep the two selectors separate. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Expansion
open NativeProof EvidenceReplay

def route (tag : EvidenceSource.Selector) : Regenerate Bool where
  leaf := fun actual proved => if decide (actual = tag) && proved then some [[[-1]]] else none
  tree := fun _ _ _ => none
  components := fun _ _ => none
  pruned := fun _ _ => none

def replay (tag : EvidenceSource.Selector) (raw : Bytes) (proved : Bool) : Bool :=
  (EvidenceRead.read raw).any fun c => decide (c.translation = tag) &&
    decide (EvidenceReplay.accept EvidenceRead.read EvidenceWire.canonical (route tag)
      Consequences.kernel c.toExpected proved raw = some ())

theorem selected {tag : EvidenceSource.Selector} {yes : Bool} {c : Cert} {ms : List Matrix}
    (h : regen (route tag) yes c = some ms) :
    c.translation = tag ∧ yes = true ∧ ms = [[[-1]]] := by
  cases which : EvidenceSource.kind c.translation <;>
    simp only [regen,which,route,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  case tree => obtain ⟨_,_,_,_,_,_,bad⟩ := h; cases bad
  case pruned => obtain ⟨_,_,_,_,_,_,bad⟩ := h; cases bad
  case components => obtain ⟨_,_,_,_,_,bad,_⟩ := h; cases bad
  case leaf =>
    obtain ⟨_,_,_,_,_,_,ok⟩ := h
    split at ok
    · rename_i pass
      obtain ⟨tagged,yes⟩ := (Bool.and_eq_true _ _).mp pass
      exact ⟨of_decide_eq_true tagged,yes,(Option.some.inj ok).symm⟩
    contradiction

theorem checkedBytes {tag : EvidenceSource.Selector} {raw : Bytes} {yes : Bool}
    (ok : replay tag raw yes = true) :
    yes = true ∧ ∃ c, c.translation = tag ∧
      Accepted EvidenceRead.read EvidenceWire.canonical (route tag) Consequences.kernel c.toExpected
        true raw c [[[-1]]] := by
  simp only [replay,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨c,readOk,_,pass⟩ := ok
  obtain ⟨r,ms,success,_,_⟩ := EvidenceWire.serialized _ _ _ _ _ _ pass
  obtain ⟨tagged,proved,rfl⟩ := selected success.regenerated
  have eq : c = r := Option.some.inj (readOk.symm.trans success.decoded)
  subst r
  exact ⟨proved,c,tagged,by rw [proved] at success; exact success⟩

def joined : Modeled where
  check p raw g := (EvidenceRead.read raw).any fun c =>
    (decide (c.translation = .expanded) && replay .expanded raw (expanded p (dutyOf g))) ||
    (decide (c.translation = .computed) && replay .computed raw (computed p (dutyOf g)))
  sound := by
    intro p raw g ok m eqs
    letI : Meaning := m
    simp only [Option.any_eq_true,Bool.or_eq_true,Bool.and_eq_true] at ok
    obtain ⟨_,_,⟨_,yes⟩ | ⟨_,yes⟩⟩ := ok
    · exact asDuty.mp (expandedValid eqs (checkedBytes yes).1)
    exact asDuty.mp (computedValid eqs (checkedBytes yes).1)

end Receipts.Expansion

#print axioms Receipts.Expansion.checkedBytes
#print axioms Receipts.Expansion.joined
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
