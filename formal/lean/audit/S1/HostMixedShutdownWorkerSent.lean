import HostMixedShutdownWorkerFresh

/-! Read both captures from the actual configured spawn. The relay
    constructs the same child as the source-level shared entry proof. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Workers
open Mutex.Accept
open Duration.SharedEntry (Retirement)
variable {i tag n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {q w c : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {r t : Mutex.Table} {d : Raw.Budget} {y : Int}

open Duration.SharedEntry (duo)
variable {x : Int} {z : Mutex.Start}

theorem sentRoot (h : Listener.Configured.Dispatches p d worker v z c)
    (socket : (store v).locals[27]? = some (number x .I64))
    (parent : (store v).locals[21]? = some (number y .U64)) :
    Duration.Fresh p c ∧ c = Child.root worker z duo x y c.ctrl := by
  refine ⟨(Duration.configuredChild h).1,?_⟩
  obtain ⟨src,a,w,slots,made,sent⟩ := h.child
  simp only [parentSlots,socket,parent,number,Option.pure_def,Option.some.injEq] at slots
  subst src
  have eq := (EchoSpawn.checked.mp made).2.1.2.2
  have args : some (S1.Value.num .i64 x) = some (S1.Value.num .i64 a.socket) ∧
      some (S1.Value.num .u64 y) = some (S1.Value.num .u64 a.limit) := eq
  simp only [S1.Value.num,Option.some.injEq,S1.Value.scalar.injEq] at args
  obtain ⟨left,right⟩ := args
  cases left
  cases right
  simp only [Relay.run,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at sent
  obtain ⟨_,_,_,_,ctrl,opened,sent⟩ := sent
  split at sent <;> try contradiction
  cases sent
  have same : Relay.holds (Relay.echo duo a.socket a.limit) = Child.rights duo.mu duo.atom := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  change Relay.initial z worker 14 (Relay.echo duo a.socket a.limit) ctrl =
    Child.root worker z duo a.socket a.limit ctrl
  unfold Relay.initial
  rw [same]
  rfl

theorem sentSpawn (h : Listener.Configured.Dispatches p d worker v z c)
    (socket : (store v).locals[27]? = some (number x .I64))
    (parent : (store v).locals[21]? = some (number y .U64))
    (run : Child.spawn p worker z duo x y = some q) :
    Duration.Fresh p c ∧ c = q := by
  obtain ⟨fresh,eq⟩ := sentRoot h socket parent
  simp only [Child.spawn,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at run
  obtain ⟨_,_,_,ctrl,_,_,rfl⟩ := run
  rw [fresh.start] at ctrl
  cases ctrl
  exact ⟨fresh,eq⟩

#print axioms sentRoot
#print axioms sentSpawn
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
