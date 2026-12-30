import HostMixedReceiptAbsentMark

/-! Reopen a universal exposed by option simplification. Its range
    guard stays on the hypotheses, including while the outer index
    is instantiated in earlier whole universal facts. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Absence

def start (g : Obligation) := Contextual.norm (Indexed.absent g)

def late (p : Schema.Program) (g : Obligation) : Obligation :=
  Indexed.augment p (Fields.peel (Indexed.assumeIndex (mark (start g))))

def project (p : Schema.Program) (g : Obligation) : Option Obligation :=
  let h := late p g
  let xs := Indexed.table h
  let n := Indexed.next h
  if decide ((Indexed.absent g).claim ≠ g.claim) && Fields.safe (Indexed.next (start g)) (start g) &&
      (!xs.isEmpty && decide (xs.length ≤ 48) && xs.all (Indexed.readable h.binders) &&
      Fields.safe n (Indexed.enriched h xs)) then
    some (Fields.replace n xs (Indexed.enriched h xs))
  else none

theorem projected [Meaning] {p : Schema.Program} {g h : Obligation}
    (made : project p g = some h) (ok : h.Valid p) : g.Valid p := by
  unfold project at made
  dsimp only at made
  split at made <;> try contradiction
  rename_i seen
  cases Option.some.inj made
  simp only [Bool.and_eq_true,List.all_eq_true] at seen
  obtain ⟨⟨_,safe⟩,⟨_,checked⟩,low⟩ := seen
  have rows := Indexed.restored checked (Fields.mapped low
    (fun _ typed a mem => Indexed.integerRead typed (checked a mem)) ok)
  have opened := Indexed.arbitrary (Fields.restored (Indexed.augmented rows))
  exact Indexed.original (Contextual.normalized (marked safe opened))

end Receipts.Absence

#print axioms Receipts.Absence.projected
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
