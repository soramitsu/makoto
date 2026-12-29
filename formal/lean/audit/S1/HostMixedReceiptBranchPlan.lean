import HostMixedReceiptBranchFacts

/-! Name each choice once, prove both input arms are integer-valued,
    and then apply the checked field projection. Move auxiliary choices
    after record fields to match the order of native arithmetic columns. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Choice

def initial (g : Obligation) : Obligation :=
  Fields.replace g.binders.length (choices g) (select g (choices g))

def prepared (p : Schema.Program) (g : Obligation) : Bool :=
  let xs := choices g
  !xs.isEmpty && Fields.safe g.binders.length (select g xs) && xs.all (allowed p g.binders)

def project (p : Schema.Program) (g : Obligation) : Option Obligation :=
  if prepared p g then
    (Fields.project p (initial g)).map (place g.binders.length (choices g).length)
  else none

variable [Meaning] {p : Schema.Program} {g h : Obligation}

theorem transformed (seen : prepared p g = true) (ok : (initial g).Valid p) : g.Valid p := by
  simp only [prepared,Bool.and_eq_true,List.all_eq_true] at seen
  obtain ⟨⟨_,low⟩,arms⟩ := seen
  exact selected (Fields.mapped low (fun _ typed a mem => observed typed (arms a mem)) ok)

theorem projected (made : project p g = some h) (yes : h.Valid p) : g.Valid p := by
  unfold project at made
  split at made <;> try contradiction
  rename_i seen
  obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp made
  exact transformed seen (Fields.projected hit (placed yes))

end Receipts.Choice

#print axioms Receipts.Choice.transformed
#print axioms Receipts.Choice.projected
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
