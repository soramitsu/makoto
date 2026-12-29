import HostCellDispatch
import EchoHandoffLeave

/-! Continue the actual closure's worker activation. The data interpreter
    consumes the selected task's tape and checks each branch decision.
    The control interpreter follows the worker window, retaining the
    parent closure immediately below it. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

abbrev Mem := HostLive.Machine.Memory emptyObs
abbrev Config := Raw.Config Raw.Window
abbrev Ops := List (Nat × StmtKind × Raw.Advice)

def matchesAdvice (x y : Raw.Advice) : Bool :=
  x.condition == y.condition && x.arm == y.arm && x.valid == y.valid &&
  x.failed == y.failed && x.moreTasks == y.moreTasks && x.switches == y.switches &&
  x.folded == y.folded

def perform (p : Schema.Program) : Ops → Mem → Option Mem
  | [],m => some m
  | (_,k,a)::xs,m =>
    match HostLive.Machine.perform p m k with
    | .ok ⟨t,b,none⟩ => if matchesAdvice b a then perform p xs t else none
    | _ => none

theorem runs {p : Schema.Program} {ops : Ops} {a b : Mem}
    (trace : EchoReceive.Trace p ops a b) : perform p ops a = some b := by
  induction trace with
  | done => rfl
  | step run _ ih => simp [perform,run,matchesAdvice,ih]

def activeAt (y : Int) (q : Start) : Bool :=
  match q.data.host.calls,q.aux 1,q.aux 2 with
  | ⟨⟨7,⟨vs,[],[]⟩,[],[],none⟩,_,[⟨14,⟨xs,[],[]⟩,[],[],none⟩],1⟩,
      some (.shared (.mutex 1)),some (.shared (.atomic 2)) =>
    vs == (EchoStart.entry 1 y).locals && xs == (Child.scalars 1 y).locals &&
    (q.aux 0).isNone && (q.aux 3).isNone && clearAfterArgs q.aux
  | _,_,_ => false

def spanAt (xs : List (Nat × StmtKind)) : Option Span :=
  match (xs[4]? : Option (Nat × StmtKind)) with
  | some (14,.If (.Copy 13) [⟨.Break 0,15,sp⟩] []) => some sp
  | _ => none

def origin (c : Config) : Option (EchoStart.Body × Span) := do
  let ⟨⟨7,[.block ⟨code,0⟩],false,false⟩,
    [⟨14,[.block ⟨[⟨.Call none (.Fn 7) _ [],0,_⟩,⟨.Return none,1,_⟩],1⟩],false,false⟩],1⟩ := c
    | none
  let b ← EchoStart.read code
  let sp ← spanAt ((b.loop.tail.take 9).map fun (x : Schema.Stmt) => (x.site,x.kind))
  return (b,sp)

def install (q : Start) (c : Config) (m : Mem) : Start :=
  ⟨c,{q.data with host := m},q.aux⟩

def startAt (lim : Raw.Budget) (y : Int) (p : Schema.Program) (q : Start) : Option (Start × EchoStart.Body × Span) := do
  guard (EchoHandoff.verify p && activeAt y q)
  let (b,sp) ← origin q.ctrl
  let m ← perform p (EchoStart.initOps b.loop) q.data.host
  let c ← EchoStart.run p lim [{},{},{},{}] q.ctrl
  let .ok ⟨t,a,none⟩ := HostLive.Machine.perform p m (.Let 7 EchoStart.check) | none
  let .ok ⟨u,d,none⟩ := (HostLive.Machine.engine emptyObs).branch t (.Copy 7) | none
  guard (matchesAdvice a {} && matchesAdvice d {condition := true})
  let e ← EchoStart.run p lim (EchoStart.headChoices true) c
  let h ← EchoStart.run p lim (EchoStart.bodyChoices false) e
  return (install q h u,b,sp)

variable {p : Schema.Program} {g : Func} {z child w : Start}
  {b : EchoStart.Body} {sp : Span}

variable {lim : Raw.Budget} {y : Int}

theorem entryAt (depth : lim.depth = 3) (d : Child.Dispatch p g b z lim cells 1 y child w)
    (worker : EchoStart.Worker p g b sp) :
    activeAt y w = true ∧ origin w.ctrl = some (b,sp) := by
  constructor
  · have call : w.data.host.calls = ⟨⟨7,EchoStart.entry 1 y,[],[],none⟩,
        w.data.host.calls.input,[⟨14,Child.scalars 1 y,[],[],none⟩],1⟩ := by
      conv => lhs; rw [← show _ = w.data.host.calls from
        (rfl : (⟨w.data.host.calls.live,w.data.host.calls.input,w.data.host.calls.saved,
            w.data.host.calls.room⟩ : Calls.State) = _)]
      rw [d.service,d.suspended,d.caller,d.space,depth]
    unfold activeAt
    rw [call,d.held.2]
    change ((EchoStart.entry 1 y).locals == (EchoStart.entry 1 y).locals &&
      (Child.scalars 1 y).locals == (Child.scalars 1 y).locals && true && true && true) = true
    simp
  · obtain ⟨_,_,_,_,_,_,_,ctrl,_⟩ := d.controls
    rw [ctrl]
    change (do
      let loc ← spanAt ((b.loop.tail.take 9).map fun (x : Schema.Stmt) => (x.site,x.kind))
      return (b,loc)) = _
    rw [worker.continuation]
    rfl

def initialAt (y : Int) := EchoStart.initialized 1 y

def enteredAt (y : Int) (w : Start) (b : EchoStart.Body) : Start :=
  install w (EchoStart.cursor w.ctrl.saved 11 (b.inside 4))
    ⟨HostLive.Machine.put w.data.host.calls (EchoStart.guarded (initialAt y) 0),
      w.data.host.world,w.data.host.tape⟩

theorem startupAt (depth : lim.depth = 3) (room : 11 ≤ lim.steps)
    (d : Child.Dispatch p g b z lim cells 1 y child w)
    (worker : EchoStart.Worker p g b sp) (ok : EchoHandoff.verify p = true) :
    startAt lim y p w = some (enteredAt y w b,b,sp) ∧
    EchoStart.Round (initialAt y) 1 (EchoStart.bytes 4096) 0 0 := by
  obtain ⟨active,origin⟩ := entryAt depth d worker
  obtain ⟨init,control,visit⟩ := d.begin worker room
  rw [← d.stable.2.1,← d.stable.2.2.1] at visit init
  have branch := visit.guardControl
  have loop := (visit.body (by decide)).1
  simp only [show decide (0 < 1000000 : Prop) = true from rfl,
    show decide (0 = (4096 : Nat)) = false from rfl, if_pos (by decide : 0 < (1000000 : Nat)),
    if_neg (by decide : 0 ≠ (4096 : Nat))] at branch loop
  refine ⟨?_,visit.input⟩
  simp only [startAt,ok,active,Bool.and_self,guard,if_true,pure,
    Option.bind_eq_bind,Option.bind_some,origin,runs init,control,visit.guardRun,visit.decision,
    branch,loop]
  rfl

abbrev active := activeAt 0
abbrev start := startAt root.budget 0
abbrev initial := initialAt 0
abbrev entered := enteredAt 0

theorem entry (d : Child.Dispatch p g b z root.budget cells 1 0 child w)
    (worker : EchoStart.Worker p g b sp) :
    active w = true ∧ origin w.ctrl = some (b,sp) :=
  entryAt rfl d worker

theorem startup (d : Child.Dispatch p g b z root.budget cells 1 0 child w)
    (worker : EchoStart.Worker p g b sp) (ok : EchoHandoff.verify p = true) :
    start p w = some (entered w b,b,sp) ∧
    EchoStart.Round initial 1 (EchoStart.bytes 4096) 0 0 :=
  startupAt rfl (by decide) d worker ok

#print axioms entryAt
#print axioms startupAt
#print axioms runs
#print axioms entry
#print axioms startup
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.WorkerTurn
