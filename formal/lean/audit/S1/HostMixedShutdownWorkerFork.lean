import HostMixedShutdownWorkerRead

/-! Turn a source fork with a nonpositive receive into the worker's
    concrete obligation. The parent chooses the waiter from its capacity. -/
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

open Duration.SharedEntry (statusTypes)
variable {bs : List UInt8} {status fd : Int} {cap total : Nat}
    {f : Func} {body : Raw.Block} {l : Raw.Loop}
local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

theorem fork [Meaning] (program : Duration.SharedEntry.inspect bs = some p)
    (tested : statusTypes p = true) (code : Duration.layout p = true)
    (clear : Duration.clearEntry p = true)
    (src : Passage.Source p f body l worker slice)
    (pending : WaitingFork p f body l fd cap total v status)
    (spare : Spare v) (late : 38 ≤ v.ctrl.ticks)
    (room : 27 + (decide (waiter cap ≠ 0)).toNat ≤ worker.steps)
    (no : (v.data.host.tape 0 (Duration.SharedEntry.request status)).val.status ≤ 0) :
    ∃ c, (system).dispatch v = .spawn 14 c (Mutex.Accept.back (offeredAt v body l)) ∧
      Reads p worker system c (waiter cap) ∧ Duty p worker system c := by
  obtain ⟨_,layout⟩ := src.shape
  obtain ⟨_,_,ops⟩ := src.operations
  have wide := src.wide
  obtain ⟨child,hit,back⟩ := pending.returnsAt layout src.loop ops src.supported src.close
    spare late src.space (by omega : 5 ≤ slice) level minimum
    (Clock.renew p service minimum slice worker) caller o
  have num : waiter cap = 0 ∨ waiter cap = 1 := by
    unfold waiter
    split <;> simp
  have launch : Reads p worker system child (waiter cap) :=
    read program tested code clear (Listener.Configured.sent hit) pending.socket
      pending.live.parent pending.positive pending.signed num src.space.2 room no
  exact ⟨child,back.launch,launch,launch.duty (rules code clear) num⟩

#print axioms fork
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
