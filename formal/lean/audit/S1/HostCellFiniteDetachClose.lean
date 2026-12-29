import HostCellFiniteDetach

/-! Replay the second loop test after detach. A limit of one and one
    accepted socket force a break before any further accept. The close
    consumes the listener's actual admitted host answer. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Detach
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5900000
set_option maxRecDepth 8192

open Worker.Joint

def test : List Nat := [32,0,32,33,34,35,36,0,38,39]

def found (q : Start) : Bool :=
  match q.ctrl.live.stack with
  | .block w :: _ =>
    match Raw.machine.fetch w with
    | some (⟨.Call (some 44) (.Fn 28) [.Value (.Copy 5)] [],65,_⟩,_) => true
    | _ => false
  | _ => false

def priorClose (p : Schema.Program) (f : Func) (t : Start) : Option Start := do
  let r ← runPathAt budget p f test t
  guard (r.ctrl.ticks == 121 && slots r 1 && found r &&
    (store r).locals[24]? == some (bit true) &&
    r.data.host.world.history == [.env,.env,.net,.net])
  guard (Listener.accepts p f && r.data.host.calls.live.fid == 10 &&
    r.data.host.calls.live.views.isEmpty && HostLive.Machine.marked p Listener.close &&
    !HostReserve.marked p Listener.close && !HostBox.marked p Listener.close)
  return r

def status (r : Start) := EchoParent.status r.data.host.tape (Listener.net 1)

def closed (r : Start) : Memory :=
  let s := Goal.EchoReceive.put (store r) 44 (number (status r) .I64)
  {r.data with host := (EchoParent.action r.data.host.calls s
    (Host.charge (Listener.net 1).call.op r.data.host.world) (HostLive.Machine.tail r.data.host.tape))}

variable {p : Schema.Program} {f : Func} {q h a z t r : Start} {stop : Post.Config}

structure Closing (p : Schema.Program) (f : Func) (t r : Start) : Prop where
  loop : EchoParent.Poll (store t) 1 1 1 1
  route : ∀ o, RouteAt budget p f o test t r
  tick : r.ctrl.ticks = 121
  cap : EchoParent.Poll (store r) 1 1 1 1
  flag : (store r).locals[24]? = some (bit true)
  history : r.data.host.world.history = [.env,.env,.net,.net]
  locate : ∃ w tail loc next, r.ctrl.live.stack = .block w :: tail ∧
    Raw.machine.fetch w = some (⟨Listener.close,65,loc⟩,next)
  call : HostLive.prepare p f (store r) Listener.close = some (Listener.net 1)
  result : ∀ o, effectAt Raw.machine (generic o) p f r.data r.ctrl.live.stack =
      .ok {data := closed r}
  frame : r.aux = fixed
  separate : Separate r

theorem closing (init : Accepted p f q h a z) (spent : Spent p z stop t)
    (ok : priorClose p f t = some r) : Closing p f t r := by
  simp only [priorClose,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',List.isEmpty_iff,Option.pure_def,
    Option.some.injEq] at ok
  obtain ⟨r,walk,_,⟨⟨⟨⟨tick,s⟩,site⟩,flag⟩,history⟩,_,
    ⟨⟨⟨⟨⟨layout,active⟩,views⟩,marked⟩,reserve⟩,box⟩,rfl⟩ := ok
  have loop : EchoParent.Poll (store t) 1 1 1 1 := by
    simp only [store,spent.mem,init.mem]; exact init.poll
  have route := tracedAt spent.frame spent.separate.2.2 walk
  obtain ⟨_,free,aux,_⟩ := (route grant).result
  obtain ⟨poll,late⟩ := loopValues s (by decide)
  have call := Listener.ready (Bool.and_eq_true_iff.mp layout).1 poll.listener poll.signed
    late.2 poll.tickets
  have who : EchoParent.Caller p f r.data.host.calls := ⟨init.entry.fn,active,views⟩
  have step := EchoParent.hostStep who call rfl poll.tickets r.data.host.world r.data.host.tape
  change HostLive.Machine.perform p r.data.host Listener.close =
    .ok {data := (closed r).host} at step
  unfold found at site
  split at site <;> try contradiction
  rename_i w tail stack
  split at site <;> try contradiction
  rename_i loc next read
  refine ⟨loop,route,tick,poll,flag,history,⟨w,tail,loc,next,stack,read⟩,
    call,?_,aux.trans spent.frame,free⟩
  intro o
  change Raw.machine.fetch w = some (⟨Listener.close,65,loc⟩,next) at read
  simp only [effectAt,stack,read,generic,HostReserve.engine,HostReserve.perform,reserve,
    Bool.false_eq_true,if_false,HostBox.perform,box,step]
  rfl

#print axioms closing
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Detach
