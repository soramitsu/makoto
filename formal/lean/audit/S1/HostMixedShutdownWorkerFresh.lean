import HostMixedShutdownWorkerActive

/-! The checked spawn already gave the worker its budget. A successful
    provision and the activation fallback therefore enter the same frame. -/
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

theorem start (fresh : Duration.Fresh p q) (clear : Duration.clearEntry p = true)
    (hit : Duration.activate p worker q = some w) :
    (PoolCounter.installed p service level minimum slice worker caller o).dispatch q =
      .next w := by
  obtain ⟨actor,empty⟩ := fresh.initial clear
  have other : q.ctrl.live.fid ≠ 10 := by rw [actor];decide
  have saved : q.ctrl.saved = [] := by
    have opened := fresh.start
    simp only [Raw.beginAt,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at opened
    obtain ⟨_,_,_,_,eq⟩ := opened
    rw [←eq]
  have enter := Duration.activated hit
  have eq : beginWorker worker q q.data.host.tape = q := by
    unfold beginWorker
    simp only [saved,List.length_nil,Nat.zero_add,←enter.depth.1]
  have same : (PoolCounter.installed p service level minimum slice worker caller o).dispatch q =
      (Duration.enable p worker
        (Duration.withWaiter p service level minimum slice worker 0 o)).dispatch q := by
    simp only [PoolCounter.installed,FirstPair.machineAt,OptionStep.route,Duration.enable,
      Duration.withWaiter,Listener.transparent empty,Listener.Configured.workerAt other,
      OptionStep.returning,Listener.Configured.untouched other]
  rw [same]
  change Duration.amend p worker q ((Duration.withWaiter p service level minimum slice worker 0 o).dispatch q) = _
  rw [Duration.waiterAgreement q other,fresh.dispatch clear]
  cases onSocket : Relay.Entry.Socket.enter p q <;>
    simp [Rounds.provision,onSocket,eq,enter.replay,Duration.amend,hit]

#print axioms start
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
