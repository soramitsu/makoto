import HostCellStep
import HostEchoLaunch
import EchoStartHandoff

/-! Split a delivered worker snapshot into its scalar store and its
    two live rights. The raw call moves both rights to the callee.
    The saved activation has only the two copied integers. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Child
open Schema Raw.Full Raw.Full.Goal EchoParent SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {p : Schema.Program} {f g h : Func}
  {c : Cells} {x y : Int} {out : Out} {body : EchoStart.Body} {sp : Span}

def scalars (x y : Int) : Store :=
  ⟨[number x .I64,Raw.Full.empty,Raw.Full.empty,number y .U64],[],[]⟩

def rights (m a : Handle) : S1.Frame
  | 1 => some (wrapped m)
  | 2 => some (wrapped a)
  | _ => none

def root (b : Raw.Budget) (source : Node obs) (c : Cells) (x y : Int)
    (ctrl : Raw.Config Raw.Window) : Node obs :=
  ⟨ctrl,{source.data with host := {source.data.host with
    calls := ⟨⟨14,scalars x y,[],[],none⟩,source.data.host.calls.input,[],b.depth-1⟩}},
    rights c.mu c.atom⟩

def spawn (p : Schema.Program) (b : Raw.Budget) (source : Node obs)
    (c : Cells) (x y : Int) : Option (Node obs) := do
  guard (0 < b.depth && EchoClosure.check p)
  let ctrl ← Raw.beginAt Raw.machine p 14
  let child := root b source c x y ctrl
  guard (Calls.shape p child.data.host.calls)
  return child

theorem ready [Meaning] (d : Launch.Delivered p f out c x y)
    (atClosure : p.fns[14]? = some h) (point : EchoStart.Worker p g body sp) :
    Raw.Data.inRange .I64 x = true ∧ Raw.Data.inRange .U64 y = true ∧
    typed p h (scalars x y) = true ∧ typed p g (EchoStart.entry x y) = true := by
  obtain ⟨w,_,_,_,_,fw,_,contract,_⟩ := EchoClosure.forward
    (m := c.mu) (a := c.atom) point.closure rfl rfl x y
  cases Option.some.inj (atClosure.symm.trans fw)
  obtain ⟨u,_,_,_,_,fu,_,_,_,_,_,ad,_⟩ := d.relay
  cases Option.some.inj (atClosure.symm.trans fu)
  simp only [Closure.contract,Bool.and_eq_true,decide_eq_true_eq] at contract
  obtain ⟨⟨⟨⟨⟨params,_⟩,len⟩,_⟩,_⟩,_⟩ := contract
  have types := (Closure.parameterTypes params).2.2
  obtain ⟨a,la,ta⟩ := types 0 (.Int .I64) rfl
  obtain ⟨z,lz,tz⟩ := types 3 (.Int .U64) rfl
  have signed : Raw.Data.inRange .I64 x = true := by
    have valid := ad.1.typed 0 (number x .I64) {a with ty := ThreadQuestions.carrier p a.ty} rfl
      (by simp [ThreadQuestions.erase,la])
    simpa [ta,ThreadQuestions.carrier,fits,number] using valid
  have tag : Raw.Data.inRange .U64 y = true := by
    have valid := ad.1.typed 3 (number y .U64) {z with ty := ThreadQuestions.carrier p z.ty} rfl
      (by simp [ThreadQuestions.erase,lz])
    simpa [tz,ThreadQuestions.carrier,fits,number] using valid
  have service := point.receive.types
  simp only [EchoReceive.declared,Bool.and_eq_true] at service
  refine ⟨signed,tag,?_,EchoStart.initialType g point.width
    service.1.1.1.1.1.1.1.2 point.parent signed tag⟩
  simp only [typed,Bool.and_eq_true,beq_iff_eq,Static.zipAll]
  refine ⟨by simp [scalars,len,EchoClosure.types],?_⟩
  intro i v e here slot
  match i with
  | 0 =>
    rw [la] at slot
    cases slot
    cases here
    rw [ta]
    exact Static.hasFits (by rfl) (.number signed)
  | 1 | 2 => cases here; rfl
  | 3 =>
    rw [lz] at slot
    cases slot
    cases here
    rw [tz]
    exact Static.hasFits (by rfl) (.number tag)
  | _+4 => cases here

#print axioms ready

/-- Read the actual four slots, including ownership of each handle. -/
def snapshot (q : Node obs) : Option S1.Frame := do
  let ⟨[.node (.number x .I64) [],.node .hole [],.node .hole [],.node (.number y .U64) []],
    [],[]⟩ := store q | none
  guard ((q.aux 0).isNone && (q.aux 3).isNone)
  let some (.shared (.mutex a)) := q.aux 1 | none
  let some (.shared (.atomic d)) := q.aux 2 | none
  guard (decide (0 < a ∧ 0 < d ∧ a ≠ d))
  return fun
    | 0 => some (S1.Value.num .i64 x)
    | 1 => q.aux 1
    | 2 => q.aux 2
    | 3 => some (S1.Value.num .u64 y)
    | _ => none

def called (q : Node obs) (ctrl : Raw.Config Raw.Window) (x y : Int)
    (a d : Nat) : Node obs :=
  let s := q.data.host.calls
  let live : Calls.Act := ⟨7,EchoStart.entry x y,[],[],none⟩
  ⟨ctrl,{q.data with host := {q.data.host with
    calls := ⟨live,s.input,[s.live],s.room-1⟩}},fun
    | 1 => some (.shared (.mutex a))
    | 2 => some (.shared (.atomic d))
    | _ => none⟩

def enter (p : Schema.Program) (b : Raw.Budget) (q : Node obs) : Option (Node obs) := do
  let ⟨⟨14,[.block w],false,false⟩,[],0⟩ := q.ctrl | none
  let (⟨.Call none (.Fn 7) args [],0,_⟩,_) ← Raw.machine.fetch w | none
  let ⟨⟨14,_,[],[],none⟩,_,[],room⟩ := q.data.host.calls | none
  guard (0 < room && EchoClosure.check p)
  let source ← snapshot q
  let (sent,left) ← Closure.relay source args
  let some (.scalar (.num .i64 x)) := sent 0 | none
  let some (.shared (.mutex a)) := sent 1 | none
  let some (.shared (.atomic d)) := sent 2 | none
  let some (.scalar (.num .u64 y)) := sent 3 | none
  guard ((left 1).isNone && (left 2).isNone)
  let ⟨.call,.running,ctrl⟩ := Raw.step Raw.machine p b {} q.ctrl | none
  let next := called q ctrl x y a d
  guard (Calls.shape p next.data.host.calls)
  return next

theorem snapshotRoot (b : Raw.Budget) (source : Node obs) (c : Cells) (x y : Int)
    (ctrl : Raw.Config Raw.Window) :
    snapshot (root b source c x y ctrl) = some (c.worker x y).slots := by
  change (do
    guard (decide (0 < c.mutexId ∧ 0 < c.counterId ∧ c.mutexId ≠ c.counterId))
    pure (fun
      | 0 => some (S1.Value.num .i64 x)
      | 1 => rights c.mu c.atom 1
      | 2 => rights c.mu c.atom 2
      | 3 => some (S1.Value.num .u64 y)
      | _ => none)) = some (c.worker x y).slots
  rw [decide_eq_true c.legal]
  apply congrArg some
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl


variable {b : Raw.Budget} {source : Node obs} {args : List Arg} {u v : Span}

def start (args : List Arg) (u v : Span) : Raw.Config Raw.Window :=
  ⟨EchoClosure.caller args u v 0,[],0⟩

def after (args : List Arg) (u v : Span) (body : EchoStart.Body) : Raw.Config Raw.Window :=
  ⟨Raw.start Raw.machine 7 body.code,[EchoClosure.caller args u v 1],1⟩

theorem enterRoot
    (ctrl : Raw.step Raw.machine p b {} (start args u v) = ⟨.call,.running,after args u v body⟩)
    (depth : 1 < b.depth) (ok : EchoClosure.check p = true)
    (send : Closure.relay (c.worker x y).slots args =
      some ((c.worker x y).slots,EchoClosure.residue x y))
    (fit : Calls.shape p (called (root b source c x y (start args u v)) (after args u v body)
      x y c.mutexId c.counterId).data.host.calls = true) :
    enter p b (root b source c x y (start args u v)) =
      some (called (root b source c x y (start args u v)) (after args u v body)
        x y c.mutexId c.counterId) := by
  let q := root b source c x y (start args u v)
  change (do
    guard (0 < b.depth-1 && EchoClosure.check p)
    let z ← snapshot q
    let (sent,left) ← Closure.relay z args
    let some (.scalar (.num .i64 i)) := sent 0 | none
    let some (.shared (.mutex a)) := sent 1 | none
    let some (.shared (.atomic d)) := sent 2 | none
    let some (.scalar (.num .u64 j)) := sent 3 | none
    guard ((left 1).isNone && (left 2).isNone)
    let ⟨.call,.running,t⟩ := Raw.step Raw.machine p b {} (start args u v) | none
    let next := called q t i j a d
    guard (Calls.shape p next.data.host.calls)
    pure next) = _
  rw [decide_eq_true (show 0 < b.depth-1 by omega),ok,ctrl]
  simp only [q,snapshotRoot,Option.bind_eq_bind,Option.bind_some,send]
  change (do
    guard (Calls.shape p (called q (after args u v body)
      x y c.mutexId c.counterId).data.host.calls)
    some (called q (after args u v body) x y c.mutexId c.counterId)) = _
  rw [fit]
  rfl


/-- Both activation stacks describe the same call. The caller retains no
    handle, and the selected task carries the current host and heap state. -/
structure Dispatch (p : Schema.Program) (g : Func) (body : EchoStart.Body)
    (source : Node obs) (b : Raw.Budget) (c : Cells) (x y : Int)
    (child worker : Node obs) : Prop where
  controls : ∃ h args u v, p.fns[14]? = some h ∧
    h.body = some (EchoClosure.callBody args u v) ∧
    child.ctrl = start args u v ∧ worker.ctrl = after args u v body ∧
    Closure.relay (c.worker x y).slots args =
      some ((c.worker x y).slots,EchoClosure.residue x y) ∧
    (∀ n, n < b.steps → Raw.step Raw.machine p b {} ⟨EchoClosure.caller args u v 1,[],n⟩ =
      ⟨.ret,.returned,⟨EchoClosure.caller args u v 2,[],n+1⟩⟩)
  boot : Raw.beginAt Raw.machine p 14 = some child.ctrl
  ran : Raw.step Raw.machine p b {} child.ctrl = ⟨.call,.running,worker.ctrl⟩
  loaded : snapshot child = some (c.worker x y).slots
  caller : child.data.host.calls.live = ⟨14,scalars x y,[],[],none⟩
  service : worker.data.host.calls.live = ⟨7,EchoStart.entry x y,[],[],none⟩
  suspended : worker.data.host.calls.saved = [child.data.host.calls.live]
  space : worker.data.host.calls.room = b.depth-2
  stable : worker.data.host.calls.input = source.data.host.calls.input ∧
    worker.data.host.world = source.data.host.world ∧ worker.data.host.tape = source.data.host.tape ∧
    worker.data.next = source.data.next ∧ worker.data.stock = source.data.stock
  held : child.aux = rights c.mu c.atom ∧ worker.aux = rights c.mu c.atom
  free : Separate child ∧ Separate worker
  typed : Calls.shape p child.data.host.calls = true ∧ Calls.shape p worker.data.host.calls = true
  ext : FixedSlots.Active p g (EchoClosure.handles c.mu c.atom) worker.ctrl.live.stack
  present : EchoStart.RepresentsInput (c.worker x y).slots (EchoClosure.handles c.mu c.atom)
    (store worker)
  ranges : Raw.Data.inRange .I64 x = true ∧ Raw.Data.inRange .U64 y = true

theorem handoff [Meaning] (d : Launch.Delivered p f out c x y)
    (point : EchoStart.Worker p g body sp) (source : Node obs) (b : Raw.Budget)
    (step : 0 < b.steps) (depth : 1 < b.depth) :
    ∃ child worker, spawn p b source c x y = some child ∧ enter p b child = some worker ∧
      Dispatch p g body source b c x y child worker := by
  obtain ⟨h,k,args,u,v,code,atH,atK,hCode,kCode,send,first,next,active,last⟩ :=
    EchoClosure.start (m := c.mu) (a := c.atom) point.closure rfl rfl x y b step depth
  cases Option.some.inj (point.receive.worker.symm.trans atK)
  cases Option.some.inj (point.body.symm.trans kCode)
  obtain ⟨signed,tag,fit,entry⟩ := ready d atH point
  let child := root b source c x y (start args u v)
  let worker := called child (after args u v body) x y c.mutexId c.counterId
  have one : Calls.shape p child.data.host.calls = true := by
    simp [Calls.shape,Calls.State.acts,child,root,atH,fit]
  have two : Calls.shape p worker.data.host.calls = true := by
    simp [Calls.shape,Calls.State.acts,worker,called,child,root,atH,point.receive.worker,fit,entry]
  refine ⟨child,worker,?_,enterRoot next depth point.closure send two,
    ⟨⟨h,args,u,v,atH,hCode,rfl,rfl,send,last⟩,first,next,snapshotRoot ..,
      rfl,rfl,rfl,?_,⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl⟩,?_,⟨one,two⟩,
      active,EchoStart.represented ..,signed,tag⟩⟩
  · unfold spawn
    rw [point.closure,decide_eq_true (show 0 < b.depth by omega),first]
    change (do guard (Calls.shape p child.data.host.calls); some child) = _
    rw [one]
    rfl
  · change b.depth-1-1 = b.depth-2
    omega
  · constructor <;> intro i here <;> match i with
    | 0 | _+3 => contradiction
    | 1 | 2 => rfl

#print axioms handoff


/-- Continue on the very same host state, retaining the closure cursor
    underneath the ordinary initialization and first receive turn. -/
theorem Dispatch.begin {child worker : Node obs}
    (done : Dispatch p g body source b c x y child worker)
    (point : EchoStart.Worker p g body sp) (room : 11 ≤ b.steps) :
    EchoReceive.Trace p (EchoStart.initOps body.loop) worker.data.host
      ⟨Machine.put worker.data.host.calls (EchoStart.initialized x y),
        source.data.host.world,source.data.host.tape⟩ ∧
    EchoStart.run p b [{},{},{},{}] worker.ctrl =
      some (EchoStart.cursor worker.ctrl.saved 5 (body.top true)) ∧
    EchoStart.Visit p g body sp worker.data.host.calls source.data.host.world source.data.host.tape
      (EchoStart.initialized x y) x (EchoStart.bytes 4096) 0 0 b worker.ctrl.saved true 5 := by
  have act := done.service
  have live : worker.data.host.calls.live.fid = 7 := by rw [act]
  have loans : worker.data.host.calls.live.views = [] := by rw [act]
  obtain ⟨_,trace,run,visit⟩ := point.begin done.ranges.1 done.ranges.2 live loans
    source.data.host.world source.data.host.tape worker.ctrl.saved (ticks := 1) (fuel := b) room
  have replaced : Machine.put worker.data.host.calls (EchoStart.entry x y) =
      worker.data.host.calls := by
    unfold Machine.put
    rw [act]
    exact congrArg (fun a => {worker.data.host.calls with live := a}) act.symm
  rw [replaced,← done.stable.2.1,← done.stable.2.2.1] at trace
  refine ⟨?_,?_,visit⟩
  · rw [← done.stable.2.1,← done.stable.2.2.1]
    exact trace
  · obtain ⟨_,_,_,_,_,_,_,ctrl,_⟩ := done.controls
    rw [ctrl] at run ⊢
    exact run

#print axioms Dispatch.begin

end Makoto.S1.HostLive.StaticFlow.CellStep.Child
