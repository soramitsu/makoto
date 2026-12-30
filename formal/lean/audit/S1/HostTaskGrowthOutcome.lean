import HostTaskGrowthConsume

/-! Bind the selected task, raw conversion, returned auxiliary
    frame and worker rights to the exact final pool. No scheduler
    action is inserted on the already exhausted arm. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {bs : List UInt8} {p : Schema.Program} {yes allow : Bool}
    {q v u w : Mutex.Start} {r t last : Mutex.Table} {i : Nat} {x : Int}

open Mutex.Accept.Post (working)

structure Converted (p : Schema.Program) (v : Mutex.Start) (allow : Bool)
    (u : Mutex.Start) : Prop where
  consumed : Cycle.Consumed p allowance v (secondStamp true) allow u
  same : u.data = v.data
  control : Passage p allowance v.ctrl u.ctrl
  next : Again.atPC u = (if allow then 32 else 61)
  empty : ∀ i ∈ [35,36,37,39], u.aux i = none
  error : u.aux 38 = (if allow then none else some (.record 3 []))
  held : allow = true → HostSpawn.permits (working v (some 3)) (.worker 3 14)
  rights : ∃ dest,
    EchoDetach.run p (working v (if allow then some 3 else none)) =
      some ((if allow then some 3 else none),dest) ∧ u.aux = dest.slots ∧
    ∀ i tag, ¬ HostSpawn.permits dest (.worker i tag)

theorem converted (ok : Cycle.consume p allowance v = some (secondStamp true,allow,u))
    (free : cleared u allow = true) : Converted p v allow u := by
  have path := Cycle.consumed ok
  simp only [cleared,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at free
  obtain ⟨⟨empty,site⟩,record⟩ := free
  refine ⟨path,path.same,path.progress,site,fun i h => Option.isNone_iff_eq_none.mp (empty i h),
    ?_,?_,?_⟩
  · split at record <;> try contradiction
    · cases record; assumption
    · have no : allow = false := by simpa using record
      rw [no];assumption
  · intro _
    exact .inr ⟨(3,14),by simp [working,SharedCells.resume],rfl⟩
  obtain ⟨dest,ran,noWorkers,slots⟩ := path.run
  refine ⟨dest,?_,slots,?_⟩
  · cases allow <;> exact ran
  intro i tag held
  rcases held with ⟨_,_,eq⟩|⟨_,mem,_⟩
  · cases eq
  rw [noWorkers] at mem
  cases mem

structure Outcome (p : Schema.Program) (t : Mutex.Table) (v : Mutex.Start)
    (yes allow : Bool) (last : Mutex.Table) (u : Mutex.Start) : Prop where
  before : t.tasks.read 1 = some (.live 10 v)
  old : (current p).dispatch v = .fault .limit
  tick : v.ctrl.ticks = endAt yes
  boundary : spent Raw.machine allowance v.ctrl = !yes
  site : Again.atPC v = 55
  answer : v.aux 35 = some (HostSpawn.answer (if allow then some (firstFree yes) else none))
  precise : if yes then last = t.resume 1 10 u ∧
    Tasks.Step (fresh p) (.running t) (.running last) ∧ Converted p v allow u
    else last = t ∧ u = v
  live : last.tasks.read 1 = some (.live 10 u)
  time : u.ctrl.ticks = 88
  done : spent Raw.machine allowance u.ctrl = true
  denied : (fresh p).dispatch u = .fault .limit
  unchanged : last.cells = t.cells ∧ last.tasks.next = t.tasks.next ∧
    ∀ i, i ≠ 1 → last.tasks.read i = t.tasks.read i
  children : Roster last yes allow

theorem outcome (live : t.tasks.read 1 = some (.live 10 v))
    (table : roster t yes allow = true) (ok : exactTurn p v yes allow = some u) :
    ∃ last, Outcome p t v yes allow last u := by
  simp only [exactTurn,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,start,ok⟩ := ok
  obtain ⟨tick,boundary,site,answer⟩ := opening start
  split at ok <;> try contradiction
  rename_i old
  cases yes
  · simp only [Bool.false_eq_true,ite_false,Option.bind_eq_some_iff,Calls.guarded,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,endAt,rfl⟩ := ok
    obtain ⟨time,done,denied⟩ := finished endAt
    exact ⟨t,live,old,tick,boundary,site,answer,by simp,live,time,done,denied,
      ⟨rfl,rfl,fun _ _ => rfl⟩,rostered table⟩
  · simp only [ite_true,Option.bind_eq_some_iff,Prod.exists,Calls.guarded,
      Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,z,run,_,⟨⟨⟨rfl,rfl⟩,free⟩,endAt⟩,rfl⟩ := ok
    obtain ⟨time,done,denied⟩ := finished endAt
    refine ⟨t.resume 1 10 z,live,old,tick,boundary,site,answer,?_,?_,time,done,denied,
      ⟨rfl,rfl,?_⟩,(rostered table).keep _⟩
    · simp only [ite_true]
      exact ⟨trivial,.schedule live (by rw [advanced start old run];exact .next),converted run free⟩
    · simp [Tasks.Pool.resume,Tasks.Table.put]
    · intro i ne; simp [Tasks.Pool.resume,Tasks.Table.put,ne]

#print axioms converted
#print axioms outcome
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Growth
