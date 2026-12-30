import HostMixedSoloRun

/-! Discover an accept path from the actual cursor. The clock
    spent by environment parsing is not part of its identity. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
variable {q u c : Start} {xs : List Nat} {x : Int} {again : Bool}
    {m : Mutex.Machine} {o : Heap.Oracle}

def loopTop (q : Start) : Bool := match q.ctrl.live.stack with
  | [.loop l .top _,.block w] => l.site == 32 && w.pc == 22
  | _ => false

def eligible (q : Start) :=
  q.ctrl.live.fid == 10 && q.data.host.calls.live.fid == 10 && vacant q.data &&
    (Constructor.current q).isNone &&
    (place Raw.machine q.ctrl.live.stack == 25 || loopTop q)

def discover (p : Schema.Program) (b : Raw.Budget) (f : Func) : Nat → Start → Option (List Nat)
  | 0,_ => none
  | n+1,q => do
    let i := place Raw.machine q.ctrl.live.stack
    let u ← runPathAt b p f [i] q
    if header u || sharedCopy u then return [i]
    return i :: (← discover p b f n u)

open Relay.Entry.Suffix (seen recorded)

def checkRead (p : Schema.Program) (b : Raw.Budget) (q : Start) (xs : List Nat) :
    Option (Bool × Start × Int) := do
  guard (eligible q)
  let f ← p.fns[10]?
  let u ← runPathAt b p f xs q
  let [(a,r)] := seen b p f xs q | none
  let x ← result (header u) u
  guard (a.call.op == .accept && r.status == x &&
    u.data.host.world.history.length == q.data.host.world.history.length + 1 &&
    decide (q.ctrl.ticks < u.ctrl.ticks ∧ u.ctrl.ticks ≤ b.steps))
  return (header u,u,x)

def receive (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option (Bool × Start × Int) := do
  guard (eligible q)
  let f ← p.fns[10]?
  let path ← discover p b f 48 q
  checkRead p b q path

structure Read (p : Schema.Program) (b : Raw.Budget) (q : Start)
    (again : Bool) (u : Start) (x : Int) : Prop where
  atSite : eligible q = true
  path : ∃ f xs, p.fns[10]? = some f ∧ runPathAt b p f xs q = some u
  status : result again u = some x
  accept : ∃ a : HostLive.Site, a.call.op = .accept ∧ (q.data.host.tape 0 a).val.status = x
  tape : Machine.tail q.data.host.tape = u.data.host.tape
  events : u.data.host.world.history.length = q.data.host.world.history.length + 1
  time : q.ctrl.ticks < u.ctrl.ticks ∧ u.ctrl.ticks ≤ b.steps

theorem checked (ok : checkRead p b q xs = some (again,u,x)) : Read p b q again u x := by
  simp only [checkRead,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨_,site,f,slot,v,ran,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i a r log
  simp only [Option.bind_eq_some_iff,Calls.guarded,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨z,status,_,⟨⟨⟨op,eq⟩,events⟩,time⟩,rfl,rfl,rfl⟩ := ok
  obtain ⟨used,left⟩ := recorded ran
  rw [log] at used left
  exact ⟨site,⟨f,xs,slot,ran⟩,status,⟨a,op,by rw [used.1,eq]⟩,left,events,time⟩

theorem received (ok : receive p b q = some (again,u,x)) : Read p b q again u x := by
  simp only [receive,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,_,_,_,_,hit⟩ := ok
  exact checked hit

theorem Read.traced (h : Read p b q again u x) (frame : q.aux = fixed) (o : Heap.Oracle) :
    ∃ f xs, p.fns[10]? = some f ∧ RouteAt b p f o xs q u := by
  obtain ⟨f,xs,slot,run⟩ := h.path
  have vac := h.atSite
  simp only [eligible,Bool.and_eq_true] at vac
  exact ⟨f,xs,slot,tracedAt frame (separate frame vac.1.1.2) run o⟩


#print axioms checked
#print axioms received
#print axioms Read.traced
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
