import HostFlowDynamicRest
import HostMixedReceiptServiceAnswers

/-! Bind a closed selection to the public rules-two question list.
    Answers establish the declaration ledger in every compatible
    model. The allocation rows at one cursor and the outstanding
    mixed rows are separate execution duties. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared
open Schema Raw Full Raw.Full.Goal
open HostReserve.VC.Package (slot)
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {slots : List Nat} {drivers : Drivers}
    {i next : Nat} {full : Bool}

open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi

variable {observer base : List UInt8} {d : Document} {t : Packet} {ls : List Ukehi.Line}
    {profile : String} {rows : List (List UInt8)}

def guardRows (p : Schema.Program) (slots : List Nat) :=
  selection p slots && HostReserve.Bridge.declarations p && Laws.modeled p id

def mixed (bs observer : List UInt8) :
    Option (Document × Schema.Program × Packet × List Ukehi.Line) := do
  let (d,p,t,ls) ← Receipts.ServiceAnswers.inspect bs observer
  guard (guardRows p (candidates p))
  return (d,p,t,ls)

theorem parsed : mixed bs observer = some (d,p,t,ls) ↔
    Receipts.ServiceAnswers.inspect bs observer = some (d,p,t,ls) ∧
    guardRows p (candidates p) = true := by
  simp only [mixed,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.exists,Prod.mk.injEq,Calls.guarded]
  constructor
  · rintro ⟨_,_,_,_,observed,_,pass,rfl,rfl,rfl,rfl⟩
    exact ⟨observed,pass⟩
  exact fun ⟨observed,pass⟩ => ⟨_,_,_,_,observed,(),pass,rfl,rfl,rfl,rfl⟩

def Duties [Meaning] (p : Schema.Program) (slots : List Nat) (next : Nat) (drivers : Drivers) :=
  (∀ i ∈ slots, slot HostReserve.VC.Bound.verified p next i) ∧
    ∀ cursor, Rest p slots cursor drivers

theorem dutiesIff [Meaning] (checked : selection p slots = true)
    (decl : HostReserve.Bridge.declarations p = true) :
    Duties p slots next drivers ↔
      Uniform slots p ∧ ∀ cursor, Coverage.AllGoals p cursor drivers := by
  rw [Duties,← rowsIff checked decl]
  apply and_congr_right
  intro ready
  exact forall_congr' fun _ => (divide checked decl ready).symm

theorem certify (ok : mixed bs observer = some (d,p,t,ls))
    (answers : ∀ m, Raw.Full.Goal.Follows p m → @Binding.Answers m p d.inventory ls)
    (tested : ∀ m, Raw.Full.Goal.Follows p m → @Duties m p (candidates p) next drivers) :
    Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨seen,guarded⟩ := parsed.mp ok
  have dec := (Receipts.Table.readBack (Receipts.ServiceAnswers.inspected.mp seen).1).1
  simp only [guardRows,Bool.and_eq_true] at guarded
  obtain ⟨⟨checked,decl⟩,model⟩ := guarded
  have all : Coverage.Transcript.Obligations p drivers := by
    refine ⟨Laws.existsMeaning model,?_⟩
    intro m eqs
    letI : Meaning := m
    exact ⟨(Receipts.ServiceAnswers.generated seen (answers m eqs)).1,
      ((dutiesIff checked decl).mp (tested m eqs)).2⟩
  exact ⟨all,Coverage.Transcript.correct dec all⟩

theorem certifyReceipt
    (verified : Receipts.Table.verify bs observer profile base rows = some (d,p,t,ls))
    (two : Receipts.version d = .two) (checked : guardRows p (candidates p) = true)
    (tested : ∀ m, Raw.Full.Goal.Follows p m → @Duties m p (candidates p) next drivers) :
    Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  have h := Receipts.Table.checked verified
  have seen := Receipts.ServiceAnswers.inspected.mpr ⟨h.audited,two⟩
  apply certify (parsed.mpr ⟨seen,checked⟩) _ tested
  intro m eqs
  letI : Meaning := m
  exact (h.printed.bound.service two).mp (h.valid m eqs)

#print axioms parsed
#print axioms dutiesIff
#print axioms certify
#print axioms certifyReceipt
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared
