import EchoParentSpawn

/-! A granted child has precisely the projected slots of the accepted
    visit. Its closure enters the worker and the worker consumes one
    admitted receive reply. Worker scheduling may interleave arbitrary
    actions before this prefix, so its starting world and tape are free. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoParent
open Schema Raw Raw.Full Raw.Full.Goal
open EchoReceive (put putOther copy numberLive bitLive)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {m : Calls.State} {s t : Store}
    {obs : Machine.Obs} {w : Effects.World} {rs : Machine.Tape obs} {v : Full.Value}
    {i j : Nat} {x y : Int}

open EchoStart (entry initialized bytes guarded roundOps)
open EchoReceive (Trace)
variable {c : Cells} {socket task : Int} {up : Store} {b : EchoStart.Body} {sp : Schema.Span}

def FirstRead (p : Schema.Program) (f : Func) (b : EchoStart.Body) (sp : Schema.Span)
    (c : Cells) (socket task : Int) (child : HostSpawn.Snapshot)
    (m : Calls.State) (w : Effects.World) (rs : Machine.Tape obs) (fuel : Budget) : Prop :=
  let initial := EchoStart.entry socket task
  let fresh := EchoStart.initialized socket task
  let a := EchoReceive.site socket (bytes 4096) 0
  let r := (rs 0 a).val
  child.grants = (c.worker socket task).grants ∧
  ∃ closure args x y,
    p.fns[14]? = some closure ∧ closure.body = some (EchoClosure.callBody args x y) ∧
    p.fns[7]? = some f ∧ f.body = some b.code ∧
    Closure.relay child.slots args =
      some (EchoShared.child c.mu c.atom socket task,EchoClosure.residue socket task) ∧
    Raw.beginAt machine p 14 = some ⟨EchoClosure.caller args x y 0,[],0⟩ ∧
    Raw.step machine p fuel {} ⟨EchoClosure.caller args x y 0,[],0⟩ =
      ⟨.call,.running,⟨Raw.start machine 7 b.code,[EchoClosure.caller args x y 1],1⟩⟩ ∧
    FixedSlots.Active p f (EchoClosure.handles c.mu c.atom) (Raw.start machine 7 b.code).stack ∧
    EchoStart.RepresentsInput child.slots (EchoClosure.handles c.mu c.atom) initial ∧
    typed p f initial = true ∧
    Trace p (EchoStart.initOps b.loop) (action m initial w rs) (action m fresh w rs) ∧
    EchoStart.run p fuel [{},{},{},{}] ⟨Raw.start machine 7 b.code,[EchoClosure.caller args x y 1],1⟩ =
      some (EchoStart.cursor [EchoClosure.caller args x y 1] 5 (b.top true)) ∧
    EchoStart.Visit p f b sp m w rs fresh socket (bytes 4096) 0 0 fuel
      [EchoClosure.caller args x y 1] true 5 ∧
    0 < a.call.n ∧
    prepare p f (EchoReceive.space (EchoStart.tested fresh 0 0) 0) EchoReceive.kind = some a ∧
    ∃ out, Trace p (roundOps b.loop.breakSpan 0 ++ EchoReceive.path sp (decide (r.status ≤ 0)))
      (action m (guarded fresh 0) w rs) (action m out (Host.charge a.call.op w) (Machine.tail rs)) ∧
      EchoReceive.Result socket (bytes 4096) 0 r out

def Receives (p : Schema.Program) (f : Func) (b : EchoStart.Body) (sp : Schema.Span)
    (c : Cells) (socket task : Int) (child : HostSpawn.Snapshot) :=
  ∀ (m : Calls.State), m.live.fid = 7 → m.live.views = [] →
  ∀ (w : Effects.World) (obs : Machine.Obs) (rs : Machine.Tape obs) (fuel : Budget),
    11 ≤ fuel.steps → 1 < fuel.depth → FirstRead p f b sp c socket task child m w rs fuel

theorem Fork.start (h : Fork p c socket task up) (point : EchoStart.Worker p f b sp) :
    Receives p f b sp c socket task (c.worker socket task) := by
  intro m active views w obs rs fuel room depth
  obtain ⟨closure,args,x,y,idx,body,pass,initial,step,ext,repr,fit,init,ctrl,visit,_⟩ :=
    point.handoff (mu := c.mu) (at' := c.atom) rfl rfl h.signed h.unsigned active views w rs room depth
  exact ⟨rfl,closure,args,x,y,idx,body,point.receive.worker,point.body,pass,initial,step,ext,
    repr,fit,init,ctrl,visit,visit.request (by decide) (by decide)⟩

open HostSpawn Tasks Tasks.Rights

theorem Fork.scheduled {X F : Type} [DecidableEq X] {driver : Tasks.Machine Snapshot X F}
    {r after : Tasks.Pool Snapshot X} {root : Tag} {spec : Tasks.Spec Snapshot X}
    (h : Fork p c socket task up) (point : EchoStart.Worker p f b sp)
    (dispatcher : driver.dispatch (c.parent socket task) =
      issue (c.parent socket task) (EchoSpawn.request (c.parent socket task) (c.args socket task)))
    (good : Good permits r) (valid : r.Valid spec root)
    (live : r.tasks.read mainId = some (.live 10 (c.parent socket task)))
    (ran : Fire driver r mainId 10 (driver.dispatch (c.parent socket task)) (.running after)) :
    Tasks.Step driver (.running r) (.running after) ∧ Good permits after ∧ after.cells = r.cells ∧
    ((after.tasks.next = r.tasks.next ∧ after.tasks.read r.tasks.next = none ∧
       ∃ back, after.tasks.read mainId = some (.live 10 back) ∧ back.slots 35 = some (.optional none)) ∨
     (after.tasks.next = r.tasks.next + 1 ∧
       (∀ k, Holds permits after k (.worker r.tasks.next 14) ↔ k = mainId) ∧
       ∃ back child, after.tasks.read mainId = some (.live 10 back) ∧
         back.slots 35 = some (.optional (some (.task r.tasks.next))) ∧
         after.tasks.read r.tasks.next = some (.live 14 child) ∧
         Receives p f b sp c socket task child)) := by
  obtain ⟨step,sound,cells,cases⟩ := EchoSpawn.scheduled h.ready.1 dispatcher good valid live ran
  refine ⟨step,sound,cells,?_⟩
  rcases cases with ⟨back,tick,absent⟩ | ⟨back,tick,worker,grants⟩
  · exact .inl ⟨tick,absent,_,back,(EchoSpawn.resumed h.ready.1 none).2.1⟩
  · exact .inr ⟨tick,grants,_,_,back,(EchoSpawn.resumed h.ready.1 (some r.tasks.next)).2.1,worker,
      h.start point⟩

#print axioms Fork.start
#print axioms Fork.scheduled
end Makoto.S1.HostLive.StaticFlow.EchoParent
