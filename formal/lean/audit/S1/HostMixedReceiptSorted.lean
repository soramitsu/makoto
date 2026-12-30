import HostMixedReceiptExamples

/-! Establish the decoded order predicate for arbitrary finite
    sequence values. Neither the number of elements nor their concrete
    order is fixed by the rule. Recognize the original definition and
    prove the order over all indices in its quantified domain. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Grounded

open HostReserve.VC.Package

def ascending (d : Image) : Bool :=
  decide (List.Pairwise (· ≤ ·) (d.children.map Image.num))

theorem ordered {d : Image} (hit : ascending d = true) : Search.Ordered d := by
  have all := List.pairwise_iff_getElem.mp (of_decide_eq_true hit)
  intro i lo hi j fromI top
  by_cases same : i = j
  · subst j
    exact Int.le_refl _
  have ilt : i.toNat < d.children.length := by omega
  have jlt : j.toNat < d.children.length := by omega
  have cmp := all i.toNat j.toNat (by simpa using ilt) (by simpa using jlt) (by omega)
  simpa [Search.elem,nth,lo,show 0 ≤ j by omega,ilt,jlt] using cmp

def inOrder (p : Schema.Program) (g : Obligation) : Bool :=
  match g.claim with
  | .app 0 (.cons x .nil) => Search.recognized p &&
    (Consequences.observation Consequences.blank x g.hyps).any ascending
  | _ => false

theorem allPairs [m : Meaning] {p : Schema.Program} {g : Obligation}
    (eqs : Raw.Full.Goal.Follows p m) (yes : inOrder p g = true) : g.Valid p := by
  intro ρ _ hs
  unfold inOrder at yes
  split at yes <;> try contradiction
  rename_i x eq
  simp only [Bool.and_eq_true,Option.any_eq_true] at yes
  obtain ⟨recognized,_,read,seen⟩ := yes
  rw [eq]
  apply (Search.sortedHold (Search.exactModel recognized eqs)).mpr
  rw [Consequences.observed Consequences.vacant hs read]
  exact ordered seen

end Receipts.Grounded

#print axioms Receipts.Grounded.ordered
#print axioms Receipts.Grounded.allPairs
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
