import HostFlowDynamicChainRows
import HostMixedEcho

/-! A plan proposes overlapping groups of bodies and local call
    paths. Recheck them on the decoded program. When no allocation
    entry remains, the list of mixed tasks characterizes exactly
    the execution duties still needed after the public answers. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

structure Plan where
  ordinary : Parts
  composed : Parts
  paths : Chain.Paths

namespace Plan

def groups (plan : Plan) := plan.ordinary ++ plan.composed ++ [Chain.roots plan.paths]

def accepts (p : Schema.Program) (plan : Plan) (tasks : List Nat) : Bool :=
  guardRows p (candidates p) && valid p plan.ordinary && Pairs.checked p plan.composed &&
    Chain.checked p plan.paths &&
    ((candidates p).filter (CallsToLeaf.pending p plan.groups)).isEmpty &&
    ((remaining p (candidates p)).filter (CallsToLeaf.pending p plan.groups) == tasks)

def Pending (p : Schema.Program) (tasks : List Nat) (drivers : Drivers) :=
  ∀ m, Raw.Full.Goal.Follows p m → ∀ cursor, ∀ i ∈ tasks, @Row m p cursor drivers i

variable {p : Schema.Program} {plan : Plan} {tasks : List Nat} {drivers : Drivers}
    {bs observer base : List UInt8} {d : Document} {t : Packet} {ls : List Ukehi.Line}
    {profile : String} {rows : List (List UInt8)}

theorem fromAnswers (seen : Receipts.ServiceAnswers.inspect bs observer = some (d,p,t,ls))
    (ok : accepts p plan tasks = true)
    (answers : ∀ m, Raw.Full.Goal.Follows p m → @Binding.Answers m p d.inventory ls) :
    Pending p tasks drivers ↔ Coverage.Transcript.Obligations p drivers ∧
      Coverage.Transcript.Certified bs p drivers := by
  constructor
  · intro remainingTasks
    simp only [accepts,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨selected,checked⟩,extra⟩,links⟩,none⟩,exactList⟩ := ok
    apply Chain.fromAnswers (next := 0) (parsed.mpr ⟨seen,selected⟩) checked extra links answers
    intro m eqs
    letI : Meaning := m
    change CallsToLeaf.Rest p plan.groups (candidates p) 0 drivers
    constructor
    · intro i mem left
      have here := List.mem_filter.mpr ⟨mem,left⟩
      rw [none] at here
      contradiction
    intro cursor i mem left
    apply remainingTasks m eqs cursor i
    rw [← exactList]
    exact List.mem_filter.mpr ⟨mem,left⟩
  rintro ⟨all,_⟩ m eqs cursor i _
  letI : Meaning := m
  exact Coverage.Transcript.rows.mp ((all.2 m eqs).2 cursor) i

theorem fromReceipts (seen : Receipts.Table.verify bs observer profile base rows = some (d,p,t,ls))
    (two : Receipts.version d = .two) (ok : accepts p plan tasks = true) :
    Pending p tasks drivers ↔ Coverage.Transcript.Obligations p drivers ∧
      Coverage.Transcript.Certified bs p drivers := by
  have h := Receipts.Table.checked seen
  apply fromAnswers (Receipts.ServiceAnswers.inspected.mpr ⟨h.audited,two⟩) ok
  intro m eqs
  letI : Meaning := m
  exact (h.printed.bound.service two).mp (h.valid m eqs)

theorem empty (p : Schema.Program) (drivers : Drivers) : Pending p [] drivers := by
  simp [Pending]

/-- For an entry with empty preconditions and postconditions, a single
    parent proof suffices across all interpretations of the equations. -/
theorem parent (ok : accepts p plan [10] = true)
    (entry : Coverage.Transcript.entryShape p = true) (m : Meaning) :
    Pending p [10] drivers ↔ @Coverage.Transcript.Parent m p drivers := by
  constructor
  · intro left
    simp only [accepts,guardRows,Bool.and_eq_true] at ok
    obtain ⟨base,eqs⟩ := Laws.existsMeaning ok.1.1.1.1.1.2
    letI := base
    apply Coverage.Transcript.retain (M := base) entry
    exact (Coverage.Transcript.parent entry).mp fun cursor => left base eqs cursor 10 (by simp)
  intro safe model _ cursor i mem
  cases List.mem_singleton.mp mem
  exact (Coverage.Transcript.parent entry).mpr
    (Coverage.Transcript.retain (N := model) entry safe) cursor

#print axioms fromAnswers
#print axioms fromReceipts
#print axioms empty
#print axioms parent
end Plan
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split
