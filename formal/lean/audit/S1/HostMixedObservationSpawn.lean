import HostMixedObservationLive
import HostTaskCycleDriver

/-! Projected tapes survive both sides of a spawn, including
    failure of the launch. The relay and both option outcomes
    change task frames but issue no new host requests. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {bs : List UInt8}
    {b : Raw.Budget} {obs target other : Machine.Obs} {o : Heap.Oracle}
    {s : HostBox.Memory obs} {stmt : StmtKind} {c : Raw.Config Raw.Window}

open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Mutex (Start generic)
open Mutex.Accept
variable {q u w : Start} {worker : Raw.Budget} {ops : List Nat}
    {a : Mutex.Act} {m : Mutex.Machine} {r : HostBox.Request emptyObs}

theorem Stable.data (h : Stable q) (same : u.data = q.data) : Stable u :=
  h.same (by rw [same])

theorem Stable.spawn (h : Stable q) (child : Stable u) :
    Kept (.spawn 14 u (Mutex.Accept.back q)) := by
  have keep : node emptyObs ∘ Mutex.Accept.back q = Mutex.Accept.back q := by
    funext i
    exact (h.data (u := Mutex.Accept.back q i) rfl).fixed
  simp only [Kept,Tasks.Transport.action,keep,child.fixed]

theorem Stable.relay {src : HostSpawn.Request} {xs : List HostLive.Closure.Slot}
    (h : Stable q) (step : Relay.run p src i j xs b q = some (u,w)) : Stable u := by
  simp only [Relay.run,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at step
  obtain ⟨_,_,_,_,_,_,hit⟩ := step
  split at hit <;> try contradiction
  cases hit
  exact h.same rfl

theorem Stable.prepare {src : HostSpawn.Request}
    (h : Stable q) (step : Mutex.Accept.prepare p o q = some (u,src)) : Stable u := by
  simp only [Mutex.Accept.prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,seen,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := step
  simp only [checkPath,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def,Option.some.injEq] at seen
  obtain ⟨_,route,_,_,_,_,rfl⟩ := seen
  exact h.data (visited route).2.1

theorem Stable.offer (h : Stable q)
    (step : Relay.Entry.Socket.offer p o q = some (u,w)) :
    Kept (.spawn 14 w (Mutex.Accept.back u)) := by
  simp only [Relay.Entry.Socket.offer,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,prep,_,_,sent,rfl,rfl⟩ := step
  have ready := h.prepare prep
  exact ready.spawn (ready.relay sent)

#print axioms Stable.data
#print axioms Stable.spawn
#print axioms Stable.relay
#print axioms Stable.prepare
#print axioms Stable.offer
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Observation
