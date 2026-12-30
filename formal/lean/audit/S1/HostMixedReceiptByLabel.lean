import HostMixedReceiptRegular

/-! Establish the regular source implication independently of receipt
    replay. Public answers are indexed by observed identifier. The
    checker obtains model existence, internal laws and the agreement
    between the generated table and the observer directly. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.ByLabel
open NativeProof EvidenceReplay

def inspect (bs observer : Bytes) :
    Option (Document × Schema.Program × Packet × List Ukehi.Line) := do
  let (d,p,t,ls) ← audit bs observer
  guard (Table.localChecks p t && Regular.permits p)
  return (d,p,t,ls)

variable {bs observer base : Bytes} {profile : String} {rows : List Bytes}
    {d : Document} {p : Schema.Program} {t : Packet} {ls : List Ukehi.Line}

theorem inspected : inspect bs observer = some (d,p,t,ls) ↔
    audit bs observer = some (d,p,t,ls) ∧
    Table.localChecks p t = true ∧ Regular.permits p = true := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq,Static.guarded,Bool.and_eq_true]
  constructor
  · rintro ⟨_,_,_,_,read,_,checks,rfl,rfl,rfl,rfl⟩
    exact ⟨read,checks⟩
  exact fun ⟨read,checks⟩ => ⟨_,_,_,_,read,(),checks,rfl,rfl,rfl,rfl⟩

theorem publicOnly (ok : inspect bs observer = some (d,p,t,ls)) :
    (∀ other, Raw.Represents bs other ↔ other = p) ∧
    (∀ other, Represents observer other ↔ other = d) ∧
    (∃ m, Raw.Full.Goal.Follows p m) ∧
    ∀ m, Raw.Full.Goal.Follows p m →
      (@Ordered m p t ↔ @Binding.Answers m p d.inventory ls) := by
  obtain ⟨read,checks,_⟩ := inspected.mp ok
  obtain ⟨doc,core,printed⟩ := audited read
  obtain ⟨model,laws⟩ := (Bool.and_eq_true ..).mp checks
  refine ⟨core,doc,Laws.existsMeaning model,?_⟩
  intro m eqs
  letI : Meaning := m
  exact printed.bound.ordered.trans (and_iff_left
    (fun g mem => Laws.valid eqs (List.all_eq_true.mp laws g mem)))

theorem source [m : Meaning] (ok : inspect bs observer = some (d,p,t,ls))
    (eqs : Raw.Full.Goal.Follows p m) (answers : Binding.Answers p d.inventory ls) :
    Raw.Full.Goal.Package.Correct p ∧ HostReserve.VC.Package.Declarations p ∧
      ∀ next, HostReserve.VC.Package.AllGoals p next ∧ HostReserve.VC.Package.Correct p next ∧
        ∀ drivers, Coverage.AllGoals p next drivers ∧ Coverage.Correct bs p next drivers := by
  obtain ⟨read,checks,pass⟩ := inspected.mp ok
  obtain ⟨dec,gen⟩ := Table.readBack read
  have publicOK := (audited read).2.2.bound.answers.mp answers
  obtain ⟨body,decl,package⟩ := Regular.ofGoals pass gen checks eqs publicOK
  refine ⟨body,decl,fun next => ?_⟩
  obtain ⟨all,corr⟩ := package next
  exact ⟨all,corr,fun _ => ⟨Coverage.liftTable all,Coverage.table dec (Coverage.liftTable all)⟩⟩

theorem replayed (ok : Regular.verify bs observer profile base rows = some (d,p,t,ls)) :
    inspect bs observer = some (d,p,t,ls) ∧
    ∀ m, Raw.Full.Goal.Follows p m → @Binding.Answers m p d.inventory ls := by
  obtain ⟨hit,pass⟩ := Regular.accepted.mp ok
  have tab := Table.checked hit
  have checks : Table.localChecks p t = true := by
    simp only [Table.verify,Option.bind_eq_bind,tab.audited,Option.bind_some,Option.bind_eq_some_iff,
      Static.guarded,Bool.and_eq_true] at hit
    exact hit.choose_spec.2.choose_spec.1.1
  have seen := inspected.mpr ⟨tab.audited,checks,pass⟩
  exact ⟨seen,fun m eqs => ((publicOnly seen).2.2.2 m eqs).mp (tab.valid m eqs)⟩

end Receipts.ByLabel

#print axioms Receipts.ByLabel.inspected
#print axioms Receipts.ByLabel.publicOnly
#print axioms Receipts.ByLabel.source
#print axioms Receipts.ByLabel.replayed
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
