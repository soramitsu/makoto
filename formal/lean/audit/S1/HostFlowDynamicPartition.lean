import HostFlowDynamicPlan

/-! Each reduction works on an arbitrary partition of the bodies.
    With an empty allocation side, all remaining questions are mixed
    rows at each cursor. No permissive candidate list is needed. -/
namespace Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
open Schema Raw Full Raw.Full.Goal
open CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Coverage (Drivers)
open Coverage.Transcript (Row)
open Coverage.Transcript.ServiceRows Discharged Binding QuestionText
open Ukehi
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def validGroups (p : Schema.Program) (plan : Plan) :=
  valid p plan.ordinary && Pairs.checked p plan.composed && Chain.checked p plan.paths

def unpaid (p : Schema.Program) (plan : Plan) (ids : List Nat) :=
  ids.filter (CallsToLeaf.pending p plan.groups)

def tasks (p : Schema.Program) (plan : Plan) := unpaid p plan (slotsOf p)

variable {p : Schema.Program} {plan : Plan} {ids : List Nat} {drivers : Drivers}
    {bs observer base : List UInt8} {d : Document} {t : Packet} {ls : List Ukehi.Line}
    {profile : String} {rows : List (List UInt8)} {next : Nat}

theorem declarations (ok : validGroups p plan = true) : HostReserve.Bridge.declarations p = true := by
  simp only [validGroups,valid,Bool.and_eq_true] at ok
  exact ok.1.1.1.2

theorem partition [m : Meaning] (law : Raw.Full.Goal.Follows p m)
    (read : decodeAll bs = some p)
    (ordered : ∀ model, Raw.Full.Goal.Follows p model → @Ordered model p t)
    (ok : validGroups p plan = true) :
    Duties p ids next drivers ↔ CallsToLeaf.Rest p plan.groups ids next drivers := by
  have decl := declarations ok
  simp only [validGroups,Bool.and_eq_true] at ok
  obtain ⟨⟨ordinary,extra⟩,paths⟩ := ok
  unfold groups
  rw [Split.reduced (ordered m law) ordinary,Loops.reduced read decl ordered,
    CallsToLeaf.reduced law decl ordered,Pairs.reduced (ordered m law) ordinary extra,
    Chain.reduced law decl ordered paths]

theorem allRows [m : Meaning] (law : Raw.Full.Goal.Follows p m)
    (read : decodeAll bs = some p)
    (ordered : ∀ model, Raw.Full.Goal.Follows p model → @Ordered model p t)
    (ok : validGroups p plan = true) :
    (∀ cursor, Coverage.AllGoals p cursor drivers) ↔
      ∀ cursor, ∀ i ∈ tasks p plan, Row p cursor drivers i := by
  have reduce := partition (ids := []) (next := 0) (drivers := drivers) law read ordered ok
  constructor
  · intro all cursor i _
    exact Coverage.Transcript.rows.mp (all cursor) i
  intro left
  have rest : CallsToLeaf.Rest p plan.groups [] 0 drivers := by
    refine ⟨by simp,?_⟩
    intro cursor i mem openAtSlot
    apply left cursor
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp mem).1,openAtSlot⟩
  have remainingAll := (reduce.mpr rest).2
  intro cursor
  apply Coverage.Transcript.rows.mpr
  intro i f code idx body
  exact remainingAll cursor i (pending.mpr ⟨⟨f,code,idx,body⟩,by simp⟩) f code idx body

theorem covered [m : Meaning] (law : Raw.Full.Goal.Follows p m)
    (read : decodeAll bs = some p)
    (ordered : ∀ model, Raw.Full.Goal.Follows p model → @Ordered model p t)
    (ok : validGroups p plan = true) (done : unpaid p plan ids = []) :
    Duties p ids next drivers ↔ ∀ cursor, ∀ i ∈ tasks p plan, Row p cursor drivers i := by
  rw [partition law read ordered ok]
  constructor
  · intro rest cursor i mem
    obtain ⟨body,yes⟩ := List.mem_filter.mp mem
    have outside : i ∉ ids := by
      intro inside
      have hit : i ∈ unpaid p plan ids := List.mem_filter.mpr ⟨inside,yes⟩
      rw [done] at hit
      contradiction
    exact rest.2 cursor i (List.mem_filter.mpr ⟨body,by simpa using outside⟩) yes
  intro left
  constructor
  · intro i mem yes
    have hit : i ∈ unpaid p plan ids := List.mem_filter.mpr ⟨mem,yes⟩
    rw [done] at hit
    contradiction
  intro cursor i mem yes
  exact left cursor i (List.mem_filter.mpr ⟨(List.mem_filter.mp mem).1,yes⟩)

theorem sufficient (seen : Receipts.ServiceAnswers.inspect bs observer = some (d,p,t,ls))
    (ok : validGroups p plan = true) (model : ∃ m, Raw.Full.Goal.Follows p m)
    (answers : ∀ m, Raw.Full.Goal.Follows p m → @Binding.Answers m p d.inventory ls) :
    Pending p (tasks p plan) drivers ↔ Coverage.Transcript.Obligations p drivers ∧
      Coverage.Transcript.Certified bs p drivers := by
  have read := (Receipts.Table.readBack (Receipts.ServiceAnswers.inspected.mp seen).1).1
  have ordered : ∀ m, Raw.Full.Goal.Follows p m → @Ordered m p t := by
    intro m eqs
    letI : Meaning := m
    exact (Receipts.ServiceAnswers.publicOnly seen).2.2.2.2.mpr (answers m eqs)
  constructor
  · intro left
    have all : Coverage.Transcript.Obligations p drivers := by
      refine ⟨model,?_⟩
      intro m eqs
      letI : Meaning := m
      exact ⟨(ordered m eqs).declarations,(allRows eqs read ordered ok).mpr (left m eqs)⟩
    exact ⟨all,Coverage.Transcript.correct read all⟩
  rintro ⟨all,_⟩ m eqs
  letI : Meaning := m
  exact (allRows eqs read ordered ok).mp (all.2 m eqs).2

theorem receipt (verified : Receipts.Table.verify bs observer profile base rows = some (d,p,t,ls))
    (two : Receipts.version d = .two) (ok : validGroups p plan = true) :
    Pending p (tasks p plan) drivers ↔ Coverage.Transcript.Obligations p drivers ∧
      Coverage.Transcript.Certified bs p drivers := by
  have h := Receipts.Table.checked verified
  apply sufficient (Receipts.ServiceAnswers.inspected.mpr ⟨h.audited,two⟩) ok h.model
  intro m eqs
  letI : Meaning := m
  exact (h.printed.bound.service two).mp (h.valid m eqs)

#print axioms declarations
#print axioms partition
#print axioms allRows
#print axioms covered
#print axioms sufficient
#print axioms receipt
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
