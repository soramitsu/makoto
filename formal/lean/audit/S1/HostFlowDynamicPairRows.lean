import HostFlowDynamicPairs

/-! Additional call-closed subsets can use a mixture of ordinary and
    pair rules. Reuse the existing residual duties on their union. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Pairs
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

variable {p : Schema.Program} {parts extra : Parts} {slots : List Nat} {next : Nat}
    {drivers : Drivers} {t : Packet} {bs observer base : List UInt8} {d : Document}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)}

def checked (p : Schema.Program) (extra : Parts) :=
  extra.all fun ids => check p ids.contains

theorem pending (p : Schema.Program) (parts extra : Parts) (i : Nat) :
    CallsToLeaf.pending p (parts ++ extra) i =
      (CallsToLeaf.pending p parts i && !member extra i) := by
  simp only [CallsToLeaf.pending,Loops.pending,openAt,member,List.any_append]
  cases parts.any (fun ids => ids.contains i) <;>
    cases extra.any (fun ids => ids.contains i) <;> simp

theorem reduced [Meaning] (ordered : Ordered p t) (ready : valid p parts = true)
    (extraOK : checked p extra = true) :
    CallsToLeaf.Rest p parts slots next drivers ↔
      CallsToLeaf.Rest p (parts ++ extra) slots next drivers := by
  have entry : ∀ cursor i, member extra i = true →
      slot HostReserve.VC.Bound.verified p cursor i := by
    intro cursor i present
    obtain ⟨ids,inside,yes⟩ := List.any_eq_true.mp present
    obtain ⟨hosts,heap⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1
    exact allocation ordered (List.all_eq_true.mp extraOK ids inside) hosts heap yes cursor
  simp only [CallsToLeaf.Rest,pending,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · intro all
    exact ⟨fun i mem h => all.1 i mem h.1,
      fun cursor i mem h => all.2 cursor i mem h.1⟩
  intro left
  constructor
  · intro i mem raw
    cases h : member extra i with
    | false => exact left.1 i mem ⟨raw,h⟩
    | true => exact entry next i h
  intro cursor i mem raw
  cases h : member extra i with
  | false => exact left.2 cursor i mem ⟨raw,h⟩
  | true => exact Coverage.Transcript.ordinary (entry cursor i h)

/-- If only a parent task remains, its contract at every cursor
    is necessary and sufficient for the residual duties. -/
theorem onlyParent [Meaning] {i : Nat}
    (none : slots.filter (CallsToLeaf.pending p parts) = [])
    (single : (remaining p slots).filter (CallsToLeaf.pending p parts) = [i]) :
    CallsToLeaf.Rest p parts slots next drivers ↔ ∀ cursor, Row p cursor drivers i := by
  constructor
  · intro rest cursor
    have mem := List.mem_filter.mp (show i ∈ (remaining p slots).filter
      (CallsToLeaf.pending p parts) by simp [single])
    exact rest.2 cursor i mem.1 mem.2
  intro parent
  constructor
  · intro j inside openSlot
    have hit := List.mem_filter.mpr ⟨inside,openSlot⟩
    rw [none] at hit
    contradiction
  intro cursor j inside openSlot
  have hit := List.mem_filter.mpr ⟨inside,openSlot⟩
  rw [single,List.mem_singleton] at hit
  exact hit.symm ▸ parent cursor

theorem fromAnswers (ok : mixed bs observer = some (d,p,t,ls)) (ready : valid p parts = true)
    (extraOK : checked p extra = true)
    (answers : ∀ m, Raw.Full.Goal.Follows p m → @Binding.Answers m p d.inventory ls)
    (rest : ∀ m, Raw.Full.Goal.Follows p m →
      @CallsToLeaf.Rest m p (parts ++ extra) (candidates p) next drivers) :
    Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  apply CallsToLeaf.fromAnswers (next := next) ok ready answers
  intro m eqs
  letI : Meaning := m
  have proof := (Receipts.ServiceAnswers.publicOnly (parsed.mp ok).1).2.2.2.2.mpr (answers m eqs)
  exact (reduced proof ready extraOK).mpr (rest m eqs)

theorem fromReceipts
    (ok : Receipts.Table.verify bs observer profile base rows = some (d,p,t,ls))
    (two : Receipts.version d = .two) (selected : guardRows p (candidates p) = true)
    (ready : valid p parts = true) (extraOK : checked p extra = true)
    (rest : ∀ m, Raw.Full.Goal.Follows p m →
      @CallsToLeaf.Rest m p (parts ++ extra) (candidates p) next drivers) :
    Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  have h := Receipts.Table.checked ok
  have seen := Receipts.ServiceAnswers.inspected.mpr ⟨h.audited,two⟩
  apply fromAnswers (parsed.mpr ⟨seen,selected⟩) ready extraOK _ rest
  intro m eqs
  letI : Meaning := m
  exact (h.printed.bound.service two).mp (h.valid m eqs)

#print axioms reduced
#print axioms onlyParent
#print axioms fromAnswers
#print axioms fromReceipts
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Pairs
