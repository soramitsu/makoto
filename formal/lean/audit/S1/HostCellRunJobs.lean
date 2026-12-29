import HostCellRunFork

/-! A worker can start at either fork. Its first read uses the tape
    inherited at that particular fork. The final return is uniform in
    the old word supplied by the scheduler at the atomic operation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192

structure Job (p : Schema.Program) (o : Heap.Oracle) (child : Start) : Prop where
  ready : ∃ (w : Start) (k : Nat → Raw.Full.Value → Start),
    (host p o).dispatch child = .next w ∧
    (host p o).dispatch w = .atomic 2 3 (EchoCounter.op .service k) ∧
    ∀ x : Int, Raw.Data.inRange .U64 x = true →
      (host p o).dispatch (k 35 (EchoCounter.word x)) = .ret Raw.Full.unit

variable {p : Schema.Program} {o : Heap.Oracle} {s : Chain}
    {header launch z child next last worker source : Start} {bytes : List UInt8}
    {f decl : Func} {out : Goal.Out} {deny accept : Post.Config}

theorem job [Goal.Meaning] (checked : Decision.Checked p s launch z child decl deny accept)
    (delivered : EchoParent.Launch.Delivered p f out cells 1 0)
    (born : Child.spawn p root.budget source cells 1 0 = some worker)
    (cursor : source.data.next = 2) (no : (WorkerTurn.first source).status ≤ 0) :
    Job p o worker := by
  obtain ⟨g,frame,sender,b,sp,_,_,point⟩ := EchoHandoff.verified checked.handoff
  obtain ⟨loc,code,sites,close⟩ := checked.close
  cases Option.some.inj (close.worker.symm.trans point.worker.receive.worker)
  cases Option.some.inj (close.body.symm.trans point.worker.body)
  obtain ⟨u,w,made,entered,d⟩ := Child.handoff delivered point.worker source root.budget
    (by decide) (by decide)
  cases Option.some.inj (made.symm.trans born)
  have before : worker.data.next = 2 := by
    simp only [Child.spawn,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at born
    obtain ⟨_,_,_,_,_,_,eq⟩ := born
    rw [← eq]
    exact cursor
  have reply : (WorkerTurn.first w).status ≤ 0 := by
    unfold WorkerTurn.first
    rw [d.stable.2.2.1]
    exact no
  obtain ⟨t,_,live,_,action⟩ :=
    WorkerTurn.issued d point checked.handoff close checked.accepted reply
  refine ⟨w,WorkerTurn.continuation w b t,?_,?_,fun x range => ?_⟩
  · have old : (Choices.legacy p o).dispatch worker = .next w := dispatchChild d entered before
    simp only [host,Decision.host,Choices.machine,old,Choices.route,extend]
  · obtain ⟨_,_,_,_,_,_,_,start,_⟩ := d.controls
    have time : w.ctrl.ticks = 1 := by rw [start]; rfl
    have ready : (Decision.host p o).dispatch w = WorkerTurn.handle p w := Choices.forward d
    simp [host,ready,WorkerTurn.handle,time,action,extend]
  · let v := WorkerTurn.continuation w b t 35 (EchoCounter.word x)
    have terminal := WorkerTurn.ready d point.worker close checked.accepted live range
    have done : (Decision.host p o).dispatch v = .ret Raw.Full.unit := by
      rw [Decision.host,WorkerTurn.responds (q := v) d.held.2 rfl rfl,WorkerTurn.handle]
      change WorkerTurn.quietExit p v = _ at terminal
      simp [terminal,show v.ctrl.ticks = 20 from rfl]
    change (host p o).dispatch v = _
    simp only [host,done,extend]

/-- The fixed host tape need not be at the same offset at both forks. -/
def Quiet (rs : HostLive.Machine.Tape emptyObs) : Prop :=
  ∀ i, (rs i WorkerTurn.dataSite).val.status ≤ 0

theorem quietInput : Quiet (inputsAt 1) := by
  intro i
  by_cases small : i < 2
  · simp only [inputsAt,if_pos small]
    split
    · exact show (-2 : Int) ≤ 0 by decide
    · exact show (-1 : Int) ≤ 0 by decide
  · simp only [inputsAt,if_neg small]
    split
    · rename_i yes
      have width := (EchoReceive.window EchoStart.zeroReady yes).length
      exact False.elim ((by decide : (0 : Nat) ≠ 4096) width)
    · exact show (-1 : Int) ≤ 0 by decide

variable {m v : Memory} {d : HostBox.Change emptyObs} {stack : Raw.Spine Raw.Window}
    {b : Raw.Budget} {n : Nat} {c u : Fuel.Ctrl}

private theorem quietPerform {k : StmtKind} (ok : HostReserve.perform o p m k = .ok d)
    (quiet : Quiet m.host.tape) : Quiet d.data.host.tape := by
  unfold HostReserve.perform at ok
  split at ok
  · split at ok <;> cases ok
    exact quiet
  unfold HostBox.perform at ok
  split at ok
  · split at ok <;> cases ok
    exact quiet
  unfold HostLive.Machine.perform at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> cases ok
    exact fun i => quiet (i+1)
  · unfold HostLive.Machine.ordinary at ok
    split at ok <;> cases ok
    exact quiet

private theorem quietEffect (ok : effectAt Raw.machine (generic o) p f m stack = .ok d)
    (quiet : Quiet m.host.tape) : Quiet d.data.host.tape := by
  cases stack with
  | nil => contradiction
  | cons a tail =>
    cases a with
    | block w =>
      simp only [effectAt] at ok
      split at ok
      · exact quietPerform ok quiet
      · cases ok; exact quiet
    | loop l ph first =>
      cases ph with
      | head =>
        simp only [effectAt,generic,HostReserve.engine,HostBox.engine,HostLive.Machine.engine,
          HostLive.Machine.ordinary] at ok
        split at ok <;> cases ok
        exact quiet
      | top | body => cases ok; exact quiet

theorem quietLive (h : Live Raw.machine (generic o) p f b n c m u v) (quiet : Quiet m.host.tape) :
    Quiet v.host.tape := by
  induction h with
  | here => exact quiet
  | more go _ ih => exact ih (quietEffect go.1 quiet)

theorem quietSpawn (h : Scheduled p o s header launch z child) : Quiet z.data.host.tape := by
  have w := (Mutex.joined h.approach.joined).first
  obtain ⟨f,c,t,_,_,_,start⟩ := (Mutex.actual w.read).state
  obtain ⟨n,_,ran⟩ := (start o).trace
  have before : Quiet s.first.before.data.host.tape := quietLive ran quietInput
  have ready : Quiet (s.lastNode o).data.host.tape := by
    simp only [Chain.lastNode,h.approach.one,h.approach.two,if_true]
    change Quiet s.first.change.after.data.host.tape
    rw [(Mutex.made w.first).frame]
    exact before
  obtain ⟨_,_,setup,path⟩ := h.approach.traces
  obtain ⟨_,_,_,_,_,_,same,_⟩ := h.selected false
  have eq : z.data = launch.data := same
  rw [eq]
  exact quietLive path.result.1 (quietLive setup.result.1 ready)

private theorem spawnPlan {stmt : Stmt}
    (code : EchoShared.instruction stmt = some (.spawn 54 35 14 27 32 34 21)) :
    Raw.plan p {} stmt = .next := by
  unfold EchoShared.instruction at code
  split at code <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,reduceCtorEq,and_false,exists_false] at code
  rfl

private theorem nextBlock {q : Start} {w w' : Raw.Window} {stmt : Stmt}
    {tail : Raw.Spine Raw.Window} (stack : q.ctrl.live.stack = .block w :: tail)
    (found : Raw.machine.fetch w = some (stmt,w'))
    (code : EchoShared.instruction stmt = some (.spawn 54 35 14 27 32 34 21)) :
    (Raw.step Raw.machine p budget {} q.ctrl).state.live.stack = .block w' :: tail := by
  simp only [Raw.step,Raw.dispatch,stack,found,Raw.fetch,Bool.and_false,Bool.false_eq_true,
    if_false,spawnPlan code]
  split <;> rfl

private theorem afterSpawn (v : Visits p budget next EchoShared.launch last) :
    ∃ w tail, last.ctrl.live.stack = .block w :: tail := by
  unfold EchoShared.launch at v
  cases v with | cons _ _ _ _ _ v =>
  cases v with | cons _ _ _ _ _ v =>
  cases v with | cons _ _ _ _ _ v =>
  cases v with | cons _ _ _ _ _ v =>
  cases v with | cons stack found code _ _ endAt =>
  cases endAt
  exact ⟨_,_,nextBlock stack found code⟩

theorem exhausted {parent : Start} (second : Second p f o parent next last) :
    spent Raw.machine root.budget last.ctrl = true := by
  obtain ⟨w,tail,stack⟩ := afterSpawn second.transfer
  have pos := second.ready.2
  rw [stack] at pos
  simp only [Raw.Full.place] at pos
  cases find : Raw.machine.fetch w with
  | none => rw [find] at pos; contradiction
  | some pair => simp [spent,stack,find,second.ready.1,root]

theorem cutoff {parent : Start} (second : Second p f o parent next last) (j : Option Tasks.TaskId) :
    (host p o).dispatch (back last j) = .fault .limit := by
  let t := back last j
  have limit : spent Raw.machine root.budget t.ctrl = true := exhausted (last := last) second
  have no : atomic p root.budget t 3 = none := by
    cases h : atomic p root.budget t 3 with
    | none => rfl
    | some act =>
      obtain ⟨_,valid,_⟩ := atomicExact h
      have early : spent Raw.machine root.budget t.ctrl = false := (stepped valid).2.2.2.1
      rw [limit] at early
      contradiction
  have cost : t.ctrl.ticks = 84 := second.ready.1
  have first : t.aux 9 = none := by simp only [t,back,second.frame.1]; rfl
  have middle : t.aux 14 = none := by simp only [t,back,second.frame.1]; rfl
  have third : t.aux 13 = none := by simp only [t,back,second.frame.1]; rfl
  have held : (t.aux 12).isSome = true := by simp only [t,back,second.frame.1]; rfl
  have skip : workerTurn p t = none := by
    have empty : t.aux 1 = none := by simp only [t,back,second.frame.1]; rfl
    simp [workerTurn,empty]
  have outside : locateAt p o t = none := by simp [locateAt,launchCheck,atLoop,cost,guard]
  have old : (Choices.legacy p o).dispatch t = .fault .invalid := by
    simp [Choices.legacy,combined,first,middle,third,held,counterAct,no,rest,cost,skip,
      dispatch,outside]
  have failed : issue p o t = none := by simp [issue,cost,guard]
  change (host p o).dispatch t = _
  simp only [host,Decision.host,Choices.machine,old,Choices.route,limit,if_true,extend,failed]

theorem jobs (ok : check bytes = some (p,s,next,last,worker))
    (one : o 0 = true) (two : o 1 = true) :
    Job p o worker ∧ (∀ j : Option Tasks.TaskId, (host p o).dispatch (back last j) = .fault .limit) ∧
    ∀ {header launch z child : Start}, Scheduled p o s header launch z child → Job p o child := by
  letI : Goal.Meaning := ⟨fun _ _ => .unit,fun _ _ => False⟩
  obtain ⟨_,both,born,_⟩ := secondFork ok one two
  have read : Decision.inspect bytes = some (p,s) := by
    simp only [check,inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨_,_,_,_,base,_,_,rfl,rfl,rfl,rfl,rfl⟩ := ok
    obtain ⟨_,_,read,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl⟩ := base
    exact read
  obtain ⟨_,_,_,_,_,_,_,checked,_⟩ := Decision.inspectSound read
  obtain ⟨_,_,entry⟩ := checked.launchFn
  obtain ⟨header,launch,z,child,stop,final,f,h,_,_,_,_,second,_⟩ := both
  have cursor {header launch z child : Start} (h : Scheduled p o s header launch z child) :
      z.data.next = 2 := by
    obtain ⟨_,_,_,_,_,_,same,_⟩ := h.selected false
    have eq : z.data = launch.data := same
    rw [eq,h.approach.cursor]
  have atLast : last.data.next = 2 := second.memory.2.1.trans (cursor (z := z) h)
  have quiet : Quiet last.data.host.tape := by
    rw [second.memory.1]
    exact quietLive second.ordinary.result.1 (quietSpawn (z := z) h)
  refine ⟨job checked (h.approach.links entry).2.2 born atLast (quiet 0),cutoff second,?_⟩
  intro header launch z child scheduled
  exact job checked (scheduled.approach.links entry).2.2 scheduled.worker (cursor scheduled)
    (quietSpawn scheduled 0)

#print axioms job
#print axioms quietInput
#print axioms quietLive
#print axioms quietSpawn
#print axioms exhausted
#print axioms cutoff
#print axioms jobs
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
