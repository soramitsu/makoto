import HostMixedReceiptComplete

/-! Start from Core, the observed question document and the ordered
    receipts. Check all public positions against the regenerated packet.
    Check internal laws independently and require an interpretation of
    the decoded equations. No package-specific verdict is assumed. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
open Ukehi

namespace Receipts.Table
open NativeProof EvidenceReplay

def localChecks (p : Schema.Program) (t : Packet) : Bool :=
  Laws.modeled p id && (extra t).all (Laws.accepts p)

def verify (bs observer : Bytes) (profile : String) (base : Bytes) (rows : List Bytes) :
    Option (Document × Schema.Program × Packet × List Ukehi.Line) := do
  let (d,p,t,ls) ← audit bs observer
  let _ ← receive d profile base rows
  guard (localChecks p t && Subgoals.complete p rows d ls)
  return (d,p,t,ls)

structure Checked (bs observer : Bytes) (profile : String) (base : Bytes) (rows : List Bytes)
    (d : Document) (p : Schema.Program) (t : Packet) (ls : List Ukehi.Line) : Prop where
  audited : audit bs observer = some (d,p,t,ls)
  decoded : Raw.decodeAll bs = some p
  generated : generate p = some t
  printed : Printed p t (version d) d.inventory ls d.printed
  recorded : ∃ cs, receive d profile base rows = some cs
  replayed : Subgoals.complete p rows d ls = true
  model : ∃ m, Raw.Full.Goal.Follows p m
  valid : Discharged.Valid p t
  declared : ∀ m, Raw.Full.Goal.Follows p m → @HostReserve.VC.Package.TranscriptDeclarations m p

variable {bs observer base : Bytes} {profile : String} {rows : List Bytes}
    {d : Document} {p : Schema.Program} {t : Packet} {ls : List Ukehi.Line}

theorem readBack (ok : audit bs observer = some (d,p,t,ls)) :
    Raw.decodeAll bs = some p ∧ generate p = some t := by
  simp only [audit,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,made,eq⟩ := ok
  cases eq
  obtain ⟨core,gen,_⟩ := readIff.mp made
  rw [quickEq] at core
  exact ⟨core,gen⟩

theorem checked (ok : verify bs observer profile base rows = some (d,p,t,ls)) :
    Checked bs observer profile base rows d p t ls := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq,Static.guarded,localChecks,Bool.and_eq_true] at ok
  obtain ⟨d₀,p₀,t₀,ls₀,hit,cs,received,_,⟨⟨model,laws⟩,passed⟩,_,_,_,_⟩ := ok
  subst d₀ p₀ t₀ ls₀
  have valid : Discharged.Valid p t := by
    intro m eqs
    letI : Meaning := m
    exact (Subgoals.privateOnly eqs hit received passed).mpr fun g mem =>
      Laws.valid eqs (List.all_eq_true.mp laws g mem)
  obtain ⟨core,gen⟩ := readBack hit
  exact ⟨hit,core,gen,(audited hit).2.2,⟨cs,received⟩,passed,Laws.existsMeaning model,valid,
    fun m eqs => (valid m eqs).declarations⟩

end Receipts.Table

#print axioms Receipts.Table.readBack
#print axioms Receipts.Table.checked
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.ServiceRows.Discharged.Binding.QuestionText
