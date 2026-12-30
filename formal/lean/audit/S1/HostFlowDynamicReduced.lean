import HostFlowDynamicSubset

/-! Use the public answers to eliminate the execution duties of checked
    ordinary bodies. Keep the allocation checks for the other selected
    bodies and mixed checks at each cursor for the rest. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split
open Schema Raw Full Raw.Full.Goal
open HostReserve.VC.Package (slot)
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {parts : Parts} {slots : List Nat} {next : Nat}
    {drivers : Drivers} {t : Packet} {bs observer base : List UInt8} {d : Document}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}

def Residual [Meaning] (p : Schema.Program) (parts : Parts) (slots : List Nat)
    (next : Nat) (drivers : Drivers) :=
  (∀ i ∈ slots, openAt p parts i = true → slot HostReserve.VC.Bound.verified p next i) ∧
  ∀ cursor, ∀ i ∈ remaining p slots, openAt p parts i = true → Row p cursor drivers i

theorem reduced [Meaning] (ordered : Ordered p t) (ready : valid p parts = true) :
    Duties p slots next drivers ↔ Residual p parts slots next drivers := by
  constructor
  · exact fun all => ⟨fun i mem _ => all.1 i mem,fun cursor i mem _ => all.2 cursor i mem⟩
  intro residual
  constructor
  · intro i mem
    cases h : openAt p parts i
    · exact closed ordered ready h
    exact residual.1 i mem h
  intro cursor i mem
  cases h : openAt p parts i
  · exact row ordered ready h
  exact residual.2 cursor i mem h

theorem fromAnswers (ok : mixed bs observer = some (d,p,t,ls)) (ready : valid p parts = true)
    (answers : ∀ m, Raw.Full.Goal.Follows p m → @Binding.Answers m p d.inventory ls)
    (rest : ∀ m, Raw.Full.Goal.Follows p m →
      @Residual m p parts (candidates p) next drivers) :
    Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  apply certify (next := next) ok answers
  intro m eqs
  letI : Meaning := m
  have ordered := (Receipts.ServiceAnswers.publicOnly (parsed.mp ok).1).2.2.2.2.mpr (answers m eqs)
  exact (reduced ordered ready).mpr (rest m eqs)

theorem fromReceipts
    (ok : Receipts.Table.verify bs observer profile base rows = some (d,p,t,ls))
    (two : Receipts.version d = .two) (selected : guardRows p (candidates p) = true)
    (ready : valid p parts = true)
    (rest : ∀ m, Raw.Full.Goal.Follows p m →
      @Residual m p parts (candidates p) next drivers) :
    Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  have h := Receipts.Table.checked ok
  have seen := Receipts.ServiceAnswers.inspected.mpr ⟨h.audited,two⟩
  apply fromAnswers (parsed.mpr ⟨seen,selected⟩) ready _ rest
  intro m eqs
  letI : Meaning := m
  exact (h.printed.bound.service two).mp (h.valid m eqs)

/-- If the ordinary proofs and the argument exclusions exhaust the
    bodies, no separate host selection or execution premise is needed. -/
theorem complete (ok : Receipts.ServiceAnswers.inspect bs observer = some (d,p,t,ls))
    (model : Laws.modeled p id = true) (ready : valid p parts = true)
    (full : (slotsOf p).all (fun i => !openAt p parts i) = true)
    (answers : ∀ m, Raw.Full.Goal.Follows p m → @Binding.Answers m p d.inventory ls)
    (drivers : Drivers) :
    Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  have read := (Receipts.Table.readBack (Receipts.ServiceAnswers.inspected.mp ok).1).1
  have all : Coverage.Transcript.Obligations p drivers := by
    refine ⟨Laws.existsMeaning model,?_⟩
    intro m eqs
    letI : Meaning := m
    have ordered := (Receipts.ServiceAnswers.publicOnly ok).2.2.2.2.mpr (answers m eqs)
    refine ⟨ordered.declarations,?_⟩
    intro cursor i f code idx body
    have done : openAt p parts i = false := by
      simpa using List.all_eq_true.mp full i (bodyIndex idx body)
    exact row (next := cursor) (drivers := drivers) ordered ready done f code idx body
  exact ⟨all,Coverage.Transcript.correct read all⟩

#print axioms reduced
#print axioms fromAnswers
#print axioms fromReceipts
#print axioms complete
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split
