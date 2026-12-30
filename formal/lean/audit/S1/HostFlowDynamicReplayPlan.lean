import HostFlowDynamicReplay
import HostFlowDynamicPartition

/-! Replay and the public table independently decode the same Core
    bytes. The plan then determines the remaining ordered tasks from
    the frames. A covered host replay needs no additional executions
    beyond those tasks, irrespective of the allocator cursor. -/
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

open ValidatorBridge.Flow.Joins
open ValidatorBridge.Flow.Joins.Replay Automatic

variable {p q : Schema.Program} {plan : Plan} {ids old : List Nat} {drivers : Drivers}
    {bs observer base : List UInt8} {d : Document} {t : Packet} {ls : List Ukehi.Line}
    {profile : String} {rows : List (List UInt8)} {n next : Nat}
    {extra : Extra} {claim : Array UInt8} {xs : List Replay.Frame}

def positions (p : Schema.Program) (plan : Plan) (xs : List Replay.Frame) :=
  unpaid p plan (xs.map Replay.Frame.slot)

theorem indexOrder (p : Schema.Program) :
    ValidatorBridge.Flow.Joins.Interprocedural.bodies p = slotsOf p := by
  unfold ValidatorBridge.Flow.Joins.Interprocedural.bodies slotsOf Coverage.Transcript.ServiceRows.bodies
  induction p.fns.zipIdx with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨f,i⟩ := head
    cases h : f.body.isSome <;> simp [h,ih]

theorem frameOrder (ok : check extra bs n claim = some (p,xs)) (plan : Plan) :
    positions p plan xs = tasks p plan := by
  rw [positions,(Automatic.source ok).2.2.1,indexOrder,tasks]

theorem previous (ok : accepts p plan old = true) :
    validGroups p plan = true ∧ tasks p plan = old ∧ unpaid p plan (candidates p) = [] := by
  simp only [accepts,Bool.and_eq_true,List.isEmpty_iff,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨_,normal⟩,pairs⟩,paths⟩,none⟩,exactList⟩ := ok
  refine ⟨by simp [validGroups,normal,pairs,paths],?_,none⟩
  rw [← exactList,remaining,List.filter_filter]
  apply List.filter_congr
  intro i _
  cases left : CallsToLeaf.pending p plan.groups i
  · simp
  have away : i ∉ candidates p := by
    intro mem
    have hit := List.mem_filter.mpr ⟨mem,left⟩
    rw [none] at hit
    contradiction
  simp [away]

theorem paid (ok : accepts p plan old = true) (host : choose p n = .host ids) :
    unpaid p plan ids = [] := by
  have smaller := List.filter_subset (CallsToLeaf.pending p plan.groups)
    (Replayed.candidatesInclude host)
  change unpaid p plan ids ⊆ unpaid p plan (candidates p) at smaller
  rw [(previous ok).2.2] at smaller
  exact List.eq_nil_of_subset_nil smaller

theorem execution [m : Meaning] (law : Raw.Full.Goal.Follows p m)
    (ok : check extra bs n claim = some (p,xs)) (host : choose p n = .host ids)
    (groups : validGroups p plan = true) (done : unpaid p plan ids = [])
    (ordered : ∀ model, Raw.Full.Goal.Follows p model → @Ordered model p t) :
    Replayed.Work extra bs p n xs next drivers ↔
      ∀ cursor, ∀ i ∈ positions p plan xs, Row p cursor drivers i := by
  have read := (Automatic.restored ok).1
  rw [Goal.Subset.readExact] at read
  have decl := declarations groups
  rw [Replayed.duties ok host decl,← dutiesIff (next := next) (Replayed.closed ok host) decl,
    frameOrder ok,covered law read ordered groups done]

def Result (extra : Extra) (bs : List UInt8) (p : Schema.Program) (n : Nat)
    (xs : List Replay.Frame) (plan : Plan) (drivers : Drivers) :=
  Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers ∧
    ∀ ids, choose p n = .host ids → unpaid p plan ids = [] →
      ∀ m, Raw.Full.Goal.Follows p m → ∀ next, @Replayed.Work m extra bs p n xs next drivers

theorem combined (ok : check extra bs n claim = some (p,xs))
    (groups : validGroups p plan = true)
    (seen : Receipts.ServiceAnswers.inspect bs observer = some (d,q,t,ls))
    (model : ∃ m, Raw.Full.Goal.Follows q m)
    (answers : ∀ m, Raw.Full.Goal.Follows q m → @Binding.Answers m q d.inventory ls) :
    p = q ∧ (Pending p (positions p plan xs) drivers ↔ Result extra bs p n xs plan drivers) := by
  have read := (Receipts.Table.readBack (Receipts.ServiceAnswers.inspected.mp seen).1).1
  have same := (Automatic.source ok).1 q |>.mp ((uniqueAt read q).mpr rfl)
  subst q
  have iff := sufficient (drivers := drivers) seen groups model answers
  rw [← frameOrder ok] at iff
  refine ⟨rfl,?_⟩
  constructor
  · intro left
    have cert := iff.mp left
    refine ⟨cert.1,cert.2,?_⟩
    intro ids host done m law next
    letI : Meaning := m
    have ordered : ∀ k, Raw.Full.Goal.Follows p k → @Ordered k p t := by
      intro k follows
      letI : Meaning := k
      exact (Receipts.ServiceAnswers.publicOnly seen).2.2.2.2.mpr (answers k follows)
    exact (execution law ok host groups done ordered).mpr (left m law)
  exact fun cert => iff.mpr ⟨cert.1,cert.2.1⟩

theorem integrated (ok : check extra bs n claim = some (p,xs))
    (groups : validGroups p plan = true)
    (verified : Receipts.Table.verify bs observer profile base rows = some (d,q,t,ls))
    (two : Receipts.version d = .two) :
    p = q ∧ (Pending p (positions p plan xs) drivers ↔ Result extra bs p n xs plan drivers) := by
  have h := Receipts.Table.checked verified
  apply combined ok groups (Receipts.ServiceAnswers.inspected.mpr ⟨h.audited,two⟩) h.model
  intro m eqs
  letI : Meaning := m
  exact (h.printed.bound.service two).mp (h.valid m eqs)

theorem reused (ok : check extra bs n claim = some (p,xs))
    (host : choose p n = .host ids) (oldPlan : accepts p plan old = true)
    (verified : Receipts.Table.verify bs observer profile base rows = some (d,q,t,ls))
    (two : Receipts.version d = .two) :
    p = q ∧ (Pending p old drivers ↔
      Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers ∧
      ∀ m, Raw.Full.Goal.Follows p m → ∀ next, @Replayed.Work m extra bs p n xs next drivers) := by
  obtain ⟨groups,tasks,_⟩ := previous oldPlan
  obtain ⟨same,all⟩ := integrated (drivers := drivers) ok groups verified two
  rw [frameOrder ok,tasks] at all
  refine ⟨same,?_⟩
  constructor
  · intro left
    obtain ⟨obs,cert,full⟩ := all.mp left
    exact ⟨obs,cert,full ids host (paid oldPlan host)⟩
  rintro ⟨obs,_⟩ m eqs cursor i _
  letI : Meaning := m
  exact Coverage.Transcript.rows.mp ((obs.2 m eqs).2 cursor) i

#print axioms indexOrder
#print axioms frameOrder
#print axioms previous
#print axioms paid
#print axioms execution
#print axioms combined
#print axioms integrated
#print axioms reused
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
