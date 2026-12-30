import HostFlowDynamicBranches
import HostFlowDynamicRetry

/-! Apply independently checked chains to the remaining duties.
    A chain proves only its root. To remove intermediate entries,
    recheck each one as a separate root on the same source table. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Chain
open Schema Raw Full Raw.Full.Goal
open HostReserve.VC.Package (slot)
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

abbrev Paths := List (Nat × List Nat)

def supported (p : Schema.Program) (i : Nat) (rest : List Nat) :=
  inspect p i rest || Borrowed.inspect p i rest || Retry.inspect p i rest

def checked (p : Schema.Program) (paths : Paths) :=
  paths.all fun (i,rest) => supported p i rest

def roots (paths : Paths) := paths.map Prod.fst

variable {p : Schema.Program} {parts extra : Parts} {slots : List Nat} {next : Nat}
    {drivers : Drivers} {t : Packet} {bs observer base : List UInt8} {d : Document}
    {ls : List Ukehi.Line} {profile : String} {rows : List (List UInt8)} {paths : Paths}

theorem reduced [m : Meaning] (law : Raw.Full.Goal.Follows p m)
    (decl : HostReserve.Bridge.declarations p = true)
    (ordered : ∀ model, Raw.Full.Goal.Follows p model → @Ordered model p t)
    (ok : checked p paths = true) :
    CallsToLeaf.Rest p parts slots next drivers ↔
      CallsToLeaf.Rest p (parts ++ [roots paths]) slots next drivers := by
  have entry : ∀ cursor i, i ∈ roots paths →
      slot HostReserve.VC.Bound.verified p cursor i := by
    intro cursor i present
    obtain ⟨⟨j,rest⟩,inside,rfl⟩ := List.mem_map.mp present
    have pass : supported p j rest = true := List.all_eq_true.mp ok (j,rest) inside
    simp only [supported,Bool.or_eq_true] at pass
    rcases pass with (direct | reader) | retry
    · exact allocation law decl ordered direct cursor
    · exact HostReserve.VC.Package.slotIff.mp
        (EchoReserve.reserve decl (Borrowed.uniform law ordered reader) cursor)
    exact Retry.allocation decl retry cursor
  simp only [CallsToLeaf.Rest,Pairs.pending,Bool.and_eq_true,Bool.not_eq_true',
    member,List.any_cons,List.any_nil,Bool.or_false]
  constructor
  · intro all
    exact ⟨fun i mem h => all.1 i mem h.1,
      fun cursor i mem h => all.2 cursor i mem h.1⟩
  intro left
  constructor
  · intro i mem raw
    by_cases h : i ∈ roots paths
    · exact entry next i h
    exact left.1 i mem ⟨raw,by simpa using h⟩
  intro cursor i mem raw
  by_cases h : i ∈ roots paths
  · exact Coverage.Transcript.ordinary (entry cursor i h)
  exact left.2 cursor i mem ⟨raw,by simpa using h⟩

theorem fromAnswers (ok : mixed bs observer = some (d,p,t,ls)) (ready : valid p parts = true)
    (extraOK : Pairs.checked p extra = true) (links : checked p paths = true)
    (answers : ∀ m, Raw.Full.Goal.Follows p m → @Binding.Answers m p d.inventory ls)
    (rest : ∀ m, Raw.Full.Goal.Follows p m →
      @CallsToLeaf.Rest m p (parts ++ extra ++ [roots paths]) (candidates p) next drivers) :
    Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  obtain ⟨seen,guarded⟩ := parsed.mp ok
  have decl := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guarded).1).2
  have ordered : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t := by
    intro m eqs
    letI : Meaning := m
    exact (Receipts.ServiceAnswers.publicOnly seen).2.2.2.2.mpr (answers m eqs)
  apply Pairs.fromAnswers (next := next) ok ready extraOK answers
  intro m eqs
  letI : Meaning := m
  exact (reduced eqs decl ordered links).mpr (rest m eqs)

theorem fromReceipts
    (ok : Receipts.Table.verify bs observer profile base rows = some (d,p,t,ls))
    (two : Receipts.version d = .two) (selected : guardRows p (candidates p) = true)
    (ready : valid p parts = true) (extraOK : Pairs.checked p extra = true)
    (links : checked p paths = true)
    (rest : ∀ m, Raw.Full.Goal.Follows p m →
      @CallsToLeaf.Rest m p (parts ++ extra ++ [roots paths]) (candidates p) next drivers) :
    Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers := by
  have h := Receipts.Table.checked ok
  have seen := Receipts.ServiceAnswers.inspected.mpr ⟨h.audited,two⟩
  apply fromAnswers (parsed.mpr ⟨seen,selected⟩) ready extraOK links _ rest
  intro m eqs
  letI : Meaning := m
  exact (h.printed.bound.service two).mp (h.valid m eqs)

/-- No local execution premise is left if the checked groups and
    routes exhaust both filters on the decoded program. -/
theorem complete [Meaning] (none : slots.filter (CallsToLeaf.pending p parts) = [])
    (done : (remaining p slots).filter (CallsToLeaf.pending p parts) = []) :
    CallsToLeaf.Rest p parts slots next drivers := by
  constructor
  · intro i inside openSlot
    have hit := List.mem_filter.mpr ⟨inside,openSlot⟩
    rw [none] at hit
    contradiction
  intro cursor i inside openSlot
  have hit := List.mem_filter.mpr ⟨inside,openSlot⟩
  rw [done] at hit
  contradiction

#print axioms reduced
#print axioms fromAnswers
#print axioms fromReceipts
#print axioms complete
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Chain
