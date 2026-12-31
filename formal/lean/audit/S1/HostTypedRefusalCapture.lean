import HostTypedRefusalArgs

/-! Both launch routes deliver two scalar copies and two moved
    shared wrappers. The caller's address-free residue and ordinary
    store are independent of the scheduler's choice. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs grant root)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex (Start)
open Mutex.Accept.WorkerTurn (Config Mem)
namespace RefusalFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}


variable {src : HostSpawn.Snapshot} {d : HostSpawn.Request} {a₀ : EchoSpawn.Args}
    {x y : Int} {obs : Machine.Obs}

def slots (s : S1.Frame) (x y : Int) :=
  setSlot (setSlot s 21 (some (S1.Value.num .u64 y))) 27 (some (S1.Value.num .i64 x))

structure Capture (p : Schema.Program) (q child : Node obs) (k : Option Nat → Node obs)
    (x y : Int) : Prop where
  args : Kept (slots q.aux x y) x y
  socket : (store q).locals[27]? = some (number x .I64)
  waiter : (store q).locals[21]? = some (number y .U64)
  vacant : q.aux 35 = none
  ordinary : store child = Relay.ordinary (Relay.echo pair x y) 4
  shared : child.aux = Relay.holds (Relay.echo pair x y)
  verified : Closure.accepts p 14 7 ((Relay.echo pair x y).map Closure.Slot.ty) = true
  resumed : ∀ j, (k j).aux = setSlot q.aux 35 (some (HostSpawn.answer j)) ∧
    (k j).data.host.calls = q.data.host.calls
  code : ∃ b v w, Visits p b v EchoShared.launch w ∧ v.ctrl = q.ctrl ∧
    ∀ j, (k j).ctrl = w.ctrl

theorem unpack (hit : parentSlots q = some src) (args : Kept src.slots x y) :
    src = Mutex.attach q x y ∧ (store q).locals[27]? = some (number x .I64) ∧
    (store q).locals[21]? = some (number y .U64) := by
  unfold parentSlots at hit
  split at hit <;> try contradiction
  rename_i a sock
  split at hit <;> try contradiction
  rename_i b index
  cases hit
  have conn : some (S1.Value.num .i64 a) = some (S1.Value.num .i64 x) := args.2.2.1
  have wait : some (S1.Value.num .u64 b) = some (S1.Value.num .u64 y) := args.2.2.2
  cases conn
  cases wait
  exact ⟨rfl,sock,index⟩

theorem prepared (hit : parentSlots q = some src) (made : EchoSpawn.prepare p src 3 = some a₀) :
    Kept src.slots a₀.socket a₀.limit := by
  obtain ⟨_,⟨⟨mu,atom⟩,ready,conn,index⟩,_,_,_,accept⟩ := EchoSpawn.checked.mp made
  have members := (HostSpawn.accepted.mp accept).2
  have h1 : a₀.mu ∈ src.grants.cells := members (by simp [EchoSpawn.request])
  have h2 : a₀.count ∈ src.grants.cells := members (by simp [EchoSpawn.request])
  have granted : src.grants.cells = [pair.mu,pair.atom] := by
    unfold parentSlots at hit
    split at hit <;> try contradiction
    split at hit <;> try contradiction
    cases hit
    rfl
  rw [granted] at h1 h2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h1 h2
  rcases h1 with m|bad
  · rcases h2 with bad|t
    · cases congrArg SharedCells.Handle.kind bad
    rw [m] at mu
    rw [t] at atom
    exact ⟨⟨mu,atom⟩,ready,conn,index⟩
  cases congrArg SharedCells.Handle.kind bad

theorem delivered (hit : Relay.run p d 4 7 (Relay.echo pair x y) worker u = some (v,w)) :
    Relay.received d 4 (Relay.echo pair x y) = true ∧
    store v = Relay.ordinary (Relay.echo pair x y) 4 ∧
    v.aux = Relay.holds (Relay.echo pair x y) ∧
    Closure.accepts p d.tag 7 ((Relay.echo pair x y).map Closure.Slot.ty) = true := by
  simp only [Relay.run,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at hit
  obtain ⟨_,valid,_,_,_,_,go⟩ := hit
  split at go <;> try contradiction
  cases go
  simp only [Relay.admissible,Bool.and_eq_true] at valid
  exact ⟨valid.1.1.1.2,rfl,rfl,valid.1.1.2⟩

#print axioms unpack
#print axioms prepared
#print axioms delivered
end RefusalFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
