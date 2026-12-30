import HostFlowDynamicReplayPlan
import HostFlowDynamicDiscover

/-! Check the receipt table and the unfiltered report against one
    Core input. Discover a plan and check it before returning any
    result. Only tasks outside the selected frames may remain. -/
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
open ValidatorBridge.Flow.Joins.Replay.Automatic
namespace Unified

def verify (extra : Extra) (bs : List UInt8) (n : Nat) (claim : Array UInt8)
    (observer : List UInt8) (profile : String) (base : List UInt8) (rows : List (List UInt8)) :
    Option (Schema.Program × List Replay.Frame × List Nat) := do
  let (d,_,_,_) ← Receipts.Table.verify bs observer profile base rows
  guard (d.rules == 2)
  let (p,xs) ← check extra bs n claim
  let plan := discover p
  guard (validGroups p plan && (unpaid p plan (Replay.Automatic.kept p n)).isEmpty)
  return (p,xs,positions p plan xs)

def Complete (extra : Extra) (bs : List UInt8) (p : Schema.Program) (n : Nat)
    (xs : List Replay.Frame) (drivers : Drivers) :=
  Coverage.Transcript.Obligations p drivers ∧ Coverage.Transcript.Certified bs p drivers ∧
    ∀ m, Raw.Full.Goal.Follows p m → ∀ next, @Replayed.Work m extra bs p n xs next drivers

variable {p : Schema.Program} {plan : Plan} {ids : List Nat} {drivers : Drivers}
    {bs observer base : List UInt8} {d : Document} {t : Packet} {ls : List Ukehi.Line}
    {profile : String} {rows : List (List UInt8)} {n : Nat}
    {extra : Extra} {claim : Array UInt8} {xs : List Replay.Frame}

theorem work (ok : check extra bs n claim = some (p,xs)) (groups : validGroups p plan = true)
    (done : unpaid p plan (Replay.Automatic.kept p n) = [])
    (ordered : ∀ model, Raw.Full.Goal.Follows p model → @Ordered model p t)
    (left : Pending p (positions p plan xs) drivers) :
    ∀ m, Raw.Full.Goal.Follows p m → ∀ next, @Replayed.Work m extra bs p n xs next drivers := by
  intro m law next
  letI : Meaning := m
  have read := (Replay.Automatic.restored ok).1
  rw [frameOrder ok] at left
  have duties := (covered (next := next) (drivers := drivers) law
    (by rw [Goal.Subset.readExact] at read; exact read : decodeAll bs = some p) ordered groups done).mpr (left m law)
  refine ⟨duties.1,?_⟩
  intro cursor x _ rest
  apply duties.2 cursor x.slot
  apply pending.mpr
  obtain ⟨excluded,f,code,index,body,_⟩ := rest
  refine ⟨⟨f,code,index,body⟩,?_⟩
  intro here
  obtain ⟨s,c,ys,hit,run⟩ := (Replay.Automatic.available read).mp here
  exact excluded _ _ _ _ _ run hit

theorem excluded (ok : check extra bs n claim = some (p,xs))
    (done : unpaid p plan (Replay.Automatic.kept p n) = []) :
    ∀ i ∈ positions p plan xs, ∃ x ∈ xs, x.slot = i ∧ Replay.Automatic.Residual extra bs p n x := by
  intro i mem
  obtain ⟨seen,left⟩ := List.mem_filter.mp mem
  obtain ⟨x,inside,rfl⟩ := List.mem_map.mp seen
  rcases (Replay.Automatic.source ok).2.2.2.2.2.2 x inside with retained|outside
  · have hit : x.slot ∈ unpaid p plan (Replay.Automatic.kept p n) :=
      List.mem_filter.mpr ⟨retained.1,left⟩
    rw [done] at hit
    contradiction
  exact ⟨x,inside,rfl,outside.2⟩

theorem checked (pass : verify extra bs n claim observer profile base rows = some (p,xs,ids)) :
    (∀ q, Raw.Represents bs q ↔ q = p) ∧ claim = Replay.render p xs ∧
    xs.map Replay.Frame.slot = slotsOf p ∧
    (∀ i ∈ ids, ∃ x ∈ xs, x.slot = i ∧ Replay.Automatic.Residual extra bs p n x) ∧
    (Pending p ids drivers ↔ Complete extra bs p n xs drivers) := by
  simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Prod.exists,
    Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at pass
  obtain ⟨d,q,t,ls,verified,_,two,r,ys,replayed,_,⟨groups,done⟩,same,frames,exactList⟩ := pass
  subst r ys ids
  have version : Receipts.version d = .two := by simp [Receipts.version,two]
  obtain ⟨same,cert⟩ := integrated (drivers := drivers) replayed groups verified version
  subst q
  obtain ⟨unique,bytes,all,_⟩ := Replay.Automatic.source replayed
  refine ⟨unique,bytes,all.trans (indexOrder p),excluded replayed done,?_⟩
  constructor
  · intro left
    obtain ⟨goals,accepted,_⟩ := cert.mp left
    exact ⟨goals,accepted,work replayed groups done (Receipts.Table.checked verified).valid left⟩
  rintro ⟨goals,_,_⟩ m eqs cursor i _
  letI : Meaning := m
  exact Coverage.Transcript.rows.mp ((goals.2 m eqs).2 cursor) i

theorem complete (pass : verify extra bs n claim observer profile base rows = some (p,xs,[]))
    (drivers : Drivers) : Complete extra bs p n xs drivers :=
  (checked pass).2.2.2.2.mp (empty p drivers)

#print axioms work
#print axioms excluded
#print axioms checked
#print axioms complete
end Unified
end Makoto.S1.HostLive.StaticFlow.Dynamic.Declared.Split.Plan
