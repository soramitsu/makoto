import HostFlowDynamicCalls

/-! Remove checked caller and leaf links from the remaining allocation
    duties. The callee's own entry is still checked separately. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.CallsToLeaf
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

def pending (p : Schema.Program) (parts : Parts) (i : Nat) :=
  Loops.pending p parts i && !found p i

def Rest [Meaning] (p : Schema.Program) (parts : Parts) (slots : List Nat)
    (next : Nat) (drivers : Drivers) :=
  (∀ i ∈ slots, pending p parts i = true → slot HostReserve.VC.Bound.verified p next i) ∧
  ∀ cursor, ∀ i ∈ remaining p slots, pending p parts i = true → Row p cursor drivers i

theorem reduced [base : Meaning] (law : Raw.Full.Goal.Follows p base)
    (decl : HostReserve.Bridge.declarations p = true)
    (ordered : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t) :
    Loops.Rest p parts slots next drivers ↔ Rest p parts slots next drivers := by
  constructor
  · intro all
    exact ⟨fun i mem h => all.1 i mem (Bool.and_eq_true_iff.mp h).1,
      fun cursor i mem h => all.2 cursor i mem (Bool.and_eq_true_iff.mp h).1⟩
  intro left
  constructor
  · intro i mem raw
    cases h : found p i with
    | false => exact left.1 i mem (by simp [pending,raw,h])
    | true => exact allocation law decl ordered h next
  intro cursor i mem raw
  cases h : found p i with
  | false => exact left.2 cursor i mem (by simp [pending,raw,h])
  | true => exact Coverage.Transcript.ordinary (allocation law decl ordered h cursor)

theorem fromAnswers (ok : mixed bs observer = some (d,p,t,ls)) (ready : valid p parts = true)
    (answers : ∀ m, Raw.Full.Goal.Follows p m → @Binding.Answers m p d.inventory ls)
    (rest : ∀ m, Raw.Full.Goal.Follows p m →
      @Rest m p parts (candidates p) next drivers) :
    Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨seen,guarded⟩ := parsed.mp ok
  have decl := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guarded).1).2
  have ordered : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t := by
    intro m eqs
    letI : Meaning := m
    exact (Receipts.ServiceAnswers.publicOnly seen).2.2.2.2.mpr (answers m eqs)
  apply Loops.fromAnswers (next := next) ok ready answers
  intro m eqs
  letI : Meaning := m
  exact (reduced eqs decl ordered).mpr (rest m eqs)

theorem fromReceipts
    (ok : Receipts.Table.verify bs observer profile base rows = some (d,p,t,ls))
    (two : Receipts.version d = .two) (selected : guardRows p (candidates p) = true)
    (ready : valid p parts = true)
    (rest : ∀ m, Raw.Full.Goal.Follows p m →
      @Rest m p parts (candidates p) next drivers) :
    Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  have h := Receipts.Table.checked ok
  have seen := Receipts.ServiceAnswers.inspected.mpr ⟨h.audited,two⟩
  apply fromAnswers (parsed.mpr ⟨seen,selected⟩) ready _ rest
  intro m eqs
  letI : Meaning := m
  exact (h.printed.bound.service two).mp (h.valid m eqs)

#print axioms reduced
#print axioms fromAnswers
#print axioms fromReceipts
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.CallsToLeaf
