import HostMixedReceiptDivisionPlan

/-! Project each use of the ordered read rule into the arithmetic
    domain with a checked positive quotient, fresh typed read values
    and the original claim. Unsupported scopes remain unselected. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.OrderedReads

def observe (h : Obligation) : Option Obligation :=
  let xs := Indexed.table h
  let n := Indexed.next h
  if !xs.isEmpty && decide (xs.length ≤ 48) && xs.all (Indexed.readable h.binders) &&
      Fields.safe n (Indexed.enriched h xs) then
    some (Fields.replace n xs (Indexed.enriched h xs))
  else none

def project (p : Schema.Program) (g : Obligation) : Option Obligation :=
  if Search.recognized p then (lower (based p g)).bind observe else none

variable [m : Meaning] {p : Schema.Program} {g h : Obligation}

theorem observed (made : observe g = some h) (ok : h.Valid p) : g.Valid p := by
  unfold observe at made
  dsimp only at made
  split at made <;> try contradiction
  rename_i seen
  cases Option.some.inj made
  simp only [Bool.and_eq_true,List.all_eq_true] at seen
  obtain ⟨⟨_,checked⟩,low⟩ := seen
  exact Indexed.restored checked (Fields.mapped low
    (fun _ typed a mem => Indexed.integerRead typed (checked a mem)) ok)

theorem projected (equations : Raw.Full.Goal.Follows p m) (made : project p g = some h)
    (ok : h.Valid p) : g.Valid p := by
  unfold project at made
  split at made <;> try contradiction
  rename_i model
  obtain ⟨_,divide,observe⟩ := Option.bind_eq_some_iff.mp made
  exact prepared model equations (lowered divide (observed observe ok))

end Receipts.OrderedReads

#print axioms Receipts.OrderedReads.observed
#print axioms Receipts.OrderedReads.projected
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
