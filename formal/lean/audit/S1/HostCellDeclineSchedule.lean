import HostCellDeclineRun

/-! Extend just the two exhausted selections on the refusal path. The
    scheduler reads cell 2 for the fetch-add. The ordinary tail starts
    from the selected continuation, including the word that was read. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decline
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

def request (p : Schema.Program) (q : Start) : Option Act := do
  let f ← p.fns[10]?
  if q.ctrl.ticks == 64 && Post.here q.ctrl.live.stack == some 58 then
    let parent ← Post.extraPart p none q
    let v ← prepare p f parent
    return .atomic 2 3 (EchoCounter.op .failed (save p v))
  else
    guard (q.ctrl.ticks == 69)
    return .next (← finish p f q)

def extend (p : Schema.Program) (q : Start) : Act → Act
  | .fault .limit => (request p q).getD (.fault .limit)
  | action => action

def host (p : Schema.Program) (o : Heap.Oracle) : Mutex.Machine :=
  {Again.host p o with dispatch := fun q => extend p q ((Again.host p o).dispatch q)}

variable {p : Schema.Program} {o : Heap.Oracle} {s : Chain} {f : Func}
    {header launch z child q t parent : Start} {stop final : Post.Config}
    {r a u : Table} {act : Act}

private theorem fire {i tag : Nat} (step : Tasks.Fire (Again.host p o) a i tag act (.running u)) :
    Tasks.Fire (host p o) a i tag (extend p q act) (.running u) := by
  cases step with
  | next => exact .next
  | host a => exact .host a
  | finish a => exact .finish a
  | spawnNo => exact .spawnNo
  | spawnYes => exact .spawnYes
  | join a => exact .join a
  | newCell => exact .newCell
  | intoInner a => exact .intoInner a
  | withLock a b => exact .withLock a b
  | atomic a => exact .atomic a

theorem liftRun (ok : Tasks.Reachable (Again.host p o) (.running a) (.running u)) :
    Tasks.Reachable (host p o) (.running a) (.running u) := by
  generalize eq : Tasks.State.running u = state at ok
  induction ok generalizing u with
  | refl => cases eq; exact .refl
  | step prior move ih =>
    cases eq
    cases move with
    | schedule live action => exact .step (ih rfl) (.schedule live (fire action))

private theorem spentParent (frame : q.aux = failed) (late : 69 ≤ q.ctrl.ticks)
    (limit : spent Raw.machine root.budget q.ctrl = true) :
    (Again.host p o).dispatch q = .fault .limit := by
  have no : atomic p root.budget q 3 = none := by
    cases h : atomic p root.budget q 3 with
    | none => rfl
    | some act =>
      obtain ⟨_,valid,_⟩ := atomicExact h
      have early : spent Raw.machine root.budget q.ctrl = false := (stepped valid).2.2.2.1
      rw [limit] at early
      contradiction
  have first : q.aux 9 = none := by rw [frame]; rfl
  have middle : q.aux 14 = none := by rw [frame]; rfl
  have third : q.aux 13 = none := by rw [frame]; rfl
  have held : (q.aux 12).isSome = true := by rw [frame]; rfl
  have skip : workerTurn p q = none := by
    have empty : q.aux 1 = none := by rw [frame]; rfl
    simp [workerTurn,empty]
  have outside : locateAt p o q = none := by
    simp [locateAt,launchCheck,atLoop,show q.ctrl.ticks ≠ 57 by omega,guard]
  have old : (Choices.legacy p o).dispatch q = .fault .invalid := by
    simp [Choices.legacy,combined,first,middle,third,held,counterAct,no,rest,skip,
      dispatch,outside,show q.ctrl.ticks ≠ 38 by omega,show q.ctrl.ticks ≠ 62 by omega]
  have done : Again.issue p o q = none := by
    simp [Again.issue,show q.ctrl.ticks ≠ 64 by omega,guard]
  simp only [Again.host,Decision.host,Choices.machine,old,Choices.route,limit,if_true,Again.extend,done]

theorem issued (post : Post.FromSpawn p o s r z none stop final) (fn : p.fns[10]? = some f)
    (run : prepare p f (Post.continued z none final) = some q) :
    (host p o).dispatch (Post.suspended z none stop) =
      .atomic 2 3 (EchoCounter.op .failed (save p q)) := by
  have time : (Post.suspended z none stop).ctrl.ticks = 64 := post.path.ticks
  have site : Post.here (Post.suspended z none stop).ctrl.live.stack = some 58 := post.path.blocked
  have old : (Decision.host p o).dispatch (Post.suspended z none stop) = .fault .limit :=
    Choices.cutoff (z := z) post.path
  have prior : Again.issue p o (Post.suspended z none stop) = none := by
    simp [Again.issue,site,guard]
  simp [host,Again.host,old,Again.extend,prior,extend,request,fn,time,site,post.extra,run]

theorem resumedStep {x : Int} (h : Pending p f o parent q) (fn : p.fns[10]? = some f)
    (run : finish p f (resumed p q x) = some t) :
    (host p o).dispatch (resumed p q x) = .next t := by
  have time : (resumed p q x).ctrl.ticks = 69 := h.after.1
  have old : (Again.host p o).dispatch (resumed p q x) = .fault .limit :=
    spentParent h.frame.1 (by omega) h.after.2
  simp [host,old,extend,request,fn,time,run,guard]

theorem finished {x : Int} (done : Returned p f o q t x) (fn : p.fns[10]? = some f) :
    spent Raw.machine budget t.ctrl = true ∧ (host p o).dispatch t = .fault .limit := by
  obtain ⟨time,l,body,stack,_⟩ := done.position
  have limit : spent Raw.machine root.budget t.ctrl = true := by simp [spent,stack,time,root]
  have old : (Again.host p o).dispatch t = .fault .limit :=
    spentParent done.frame.1 (by omega) limit
  exact ⟨by simp [spent,stack,time,budget],by simp [host,old,extend,request,fn,time,guard]; rfl⟩

def charged (r : Table) (p : Schema.Program) (q : Start) :=
  EchoCounter.after r 1 10 2 3 .failed (save p q) 0

def Only (m : Mutex.Machine) (r : Table) (out : Choices.State) :=
  ∀ v, Tasks.Step m (.running r) v ↔ v = out

theorem increment (row : Choices.Row (host p o) r
    (.atomic 2 3 (EchoCounter.op .failed (save p q))) none)
    (found : r.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩) :
    Only (host p o) r (.running (charged r p q)) := by
  intro v
  rw [row.step,EchoCounter.transition (by rfl) found]
  simp [charged]

structure Refused (p : Schema.Program) (o : Heap.Oracle) (s : Chain)
    (r : Table) (z q t : Start) (stop : Post.Config) : Prop where
  reached : Tasks.Reachable (host p o) (.running s.firstPool) (.running r)
  paused : Only (host p o) r (.running (r.resume 1 10 (Post.suspended z none stop)))
  counted : let a := r.resume 1 10 (Post.suspended z none stop)
    Only (host p o) a (.running (charged a p q))
  resumed : let b := charged (r.resume 1 10 (Post.suspended z none stop)) p q
    Only (host p o) b (.running (b.resume 1 10 t))
  terminal : let b := charged (r.resume 1 10 (Post.suspended z none stop)) p q
    let c := b.resume 1 10 t
    Tasks.Reachable (host p o) (.running s.firstPool) (.running c) ∧
    Choices.Solo c t ∧ c.tasks.next = 2 ∧
    c.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 1⟩ ∧
    c.cells.read 1 = r.cells.read 1 ∧ spent Raw.machine budget t.ctrl = true ∧
    Only (host p o) c (.fault .limit)

theorem scheduled (h : Scheduled p o s header launch z child)
    (post : Post.FromSpawn p o s (resultPool (incoming s o launch) z child false) z none stop final)
    (fn : p.fns[10]? = some f)
    (run : prepare p f (Post.continued z none final) = some q)
    (after : finish p f (resumed p q 0) = some t) :
    Refused p o s (resultPool (incoming s o launch) z child false) z q t stop := by
  let r := resultPool (incoming s o launch) z child false
  let parent := Post.suspended z none stop
  let a := r.resume 1 10 parent
  let b := charged a p q
  let c := b.resume 1 10 t
  have pending := prepared post.path fn post.separate run o
  have done := returned pending after
  have prior : Tasks.Reachable (host p o) (.running s.firstPool) (.running r) :=
    liftRun (Again.liftRun (Choices.prefixRun post.reached))
  have start : Choices.Solo r (back z none) := Choices.incomingOnly.resume _
  have old : (Choices.legacy p o).dispatch (back z none) = .next parent :=
    Post.FromSpawn.dispatch (yes := false) post h.callerId h.memory
  have pause : (host p o).dispatch (back z none) = .next parent := by
    simp only [host,Again.host,Decision.host,Choices.machine,old,Choices.route,Again.extend,extend]
  have first : Only (host p o) r (.running a) := fun _ => Choices.onlyStep (start.row pause)
  have ready : Choices.Solo a parent := start.resume _
  have second : Only (host p o) a (.running b) :=
    increment (ready.row (issued post fn run)) rfl
  have active : Choices.Solo b (Decline.resumed p q 0) := ready.resume _
  have finish : Only (host p o) b (.running c) :=
    fun _ => Choices.onlyStep (active.row (resumedStep pending fn after))
  have alone : Choices.Solo c t := active.resume _
  obtain ⟨spentNow,limit⟩ := finished done fn
  have reached : Tasks.Reachable (host p o) (.running s.firstPool) (.running c) :=
    .step (.step (.step prior ((first _).mpr rfl)) ((second _).mpr rfl)) ((finish _).mpr rfl)
  have count : c.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 1⟩ := by
    change (EchoCounter.after a 1 10 2 3 .failed (save p q) 0).cells.read 2 = _
    rw [EchoCounter.contents]
    rfl
  refine ⟨prior,first,second,finish,reached,alone,rfl,count,rfl,spentNow,fun v => ?_⟩
  rw [(alone.row limit).step]
  constructor
  · rintro (fire|⟨_,no,_⟩)
    · cases fire; rfl
    · contradiction
  · rintro rfl; exact .inl .fault

#print axioms scheduled
#print axioms liftRun
#print axioms issued
#print axioms resumedStep
#print axioms finished
#print axioms increment
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decline
