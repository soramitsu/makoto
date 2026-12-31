import HostTypedExitOwners

/-! Distinguish the normal listener return from the worker's unit
    return and either refusal. The ordinary service path never issues
    the listener's success result. -/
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
namespace ExitFrames

variable {p : Schema.Program} {worker caller : Raw.Budget} {b : Raw.Budget} {q v w u z : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
variable {act : Mutex.Act} {xs : List Nat} {c : Config} {a : HostBox.Request emptyObs}


def Nonzero : Mutex.Act → Prop
  | .ret x => x ≠ number 0 .U8
  | _ => True

theorem extra (step : Cycle.extra p b q = some act) : Nonzero act := by
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp step
  dsimp only at hit
  split at hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,_,rfl⟩ := hit
    trivial
  split at hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,_,rfl⟩ := hit
    trivial
  split at hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,_,_,_,_,_,rfl⟩ := hit
    trivial
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp hit
  split at last
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at last
    obtain ⟨_,_,rfl⟩ := last
    trivial
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at last
  obtain ⟨_,_,_,_,rfl⟩ := last
  trivial

theorem again (step : Again.attempt p b q = some act) : Nonzero act := by
  simp only [Again.attempt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at step
  obtain ⟨_,_,hit⟩ := step
  split at hit
  · simp only [Option.bind_eq_some_iff] at hit
    obtain ⟨⟨j,v⟩,_,rest⟩ := hit
    cases j <;> simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at rest <;>
      obtain ⟨_,_,rfl⟩ := rest <;> trivial
  simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨_,_,_,_,rfl⟩ := hit
  trivial

theorem socket : Nonzero (Relay.Entry.Socket.action p o b q) := by
  unfold Relay.Entry.Socket.action
  split
  · split
    · split <;> trivial
    unfold Continuous.Rounds.action
    split
    · unfold Continuous.dispatch
      split <;> trivial
    · split <;> trivial
    · split <;> first | trivial | exact (by decide : Raw.Full.unit ≠ number 0 .U8)
    trivial
  split
  · trivial
  split
  · cases Relay.Entry.Socket.convert p q <;> trivial
  unfold Mutex.Accept.dispatch
  cases Relay.Entry.Socket.offer p o q with
  | none => trivial
  | some pair => cases pair;trivial

theorem cycle : Nonzero ((Cycle.driver p o b worker).dispatch q) := by
  cases hit : Cycle.extra p b q with
  | none =>
    rw [Cycle.still hit]
    by_cases limited : Relay.Entry.Socket.action p o worker q = .fault .limit
    · simp only [Again.system,Again.resume,limited]
      cases move : Again.attempt p b q with
      | none => trivial
      | some a => exact again move
    rw [Again.same limited]
    exact socket
  | some a =>
    rw [Cycle.taken hit]
    exact extra hit

theorem denied {kind : Tasks.Kind} {x : Raw.Full.Value}
    (hit : unwrap p b q kind = some (v,some x)) : x = number 2 .U8 := by
  simp only [unwrap,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists] at hit
  obtain ⟨_,_,_,_,_,go⟩ := hit
  split at go <;> simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq,reduceCtorEq,and_false,exists_false] at go
  obtain ⟨_,_,_,_,_,_,go⟩ := go
  split at go <;> simp only [Option.bind_eq_some_iff,Option.some.injEq,
    Prod.mk.injEq] at go
  · obtain ⟨_,_,_,h⟩ := go
    exact h.symm
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := go
  rfl

#print axioms extra
#print axioms again
#print axioms socket
#print axioms cycle
#print axioms denied
end ExitFrames
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
