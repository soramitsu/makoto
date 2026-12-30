import HostMixedShutdownJointRestartSource

/-! One proof of the entry phase covers every real replay. The
    existing simulation therefore applies from handoff, whether the
    final cursor is runnable, blocked, or carrying a pending wake. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt.Restart
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

open Listener.Positive (codes)
open Listener.Configured (time)
variable {x : Raw.Full.Value} {w r : Mutex.Start} {k : Signal.Choice} {now : Nat}

variable {f : Func} {body : Raw.Block} {sp : Shutdown.Spans} {fd : Int}
    {cap total phase : Nat} {a d g : Signal.Joint}
open Drain (Watch Settled)
open PoolCounter (Valid)

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

theorem First.covered (first : First p worker system v)
    (wide : 4 ≤ slice) (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true) :
    Covered p level minimum slice worker system (Signal.fresh v) := by
  intro ks u n path q live pc x reply
  have reached := first.reached wide code entry ks u n path q live pc
  obtain ⟨w,awake,_⟩ := restart reached wide live pc reply level minimum
  exact ⟨w,awake⟩

theorem replayed (wide : 4 ≤ slice) (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true)
    (check : Test p req service minimum slice worker)
    (hand : Dispatch.start p req = .handoff v)
    (hit : replay p req.budget.depth minimum slice worker
      (Projection.model p req service minimum slice worker) (Signal.fresh v) ks = some (u,n)) :
    let m := Constructor.machine p req.budget req.oracle
      (serviceAt p service req.budget.depth minimum slice worker)
    Tasks.Reachable m (Tasks.initial 10 v) (.running u.pool) ∧
      Offset.Alone.Safe m (.running u.pool) ∧
      Signal.Paid p worker u.pool (ks.map slot) := by
  unfold Test at check
  rw [hand] at check
  obtain ⟨first,pass⟩ := check
  have paid := Signal.initial p worker v
  have path := simulated installed (rules code entry) paid (first.covered wide code entry) hit
  have all := (unbounded installed (rules code entry) paid).mp pass
  have safe := safety wide code entry (first.reached wide code entry) all
  have charged := ((recorded installed hit).paid (rules code entry) paid).1
  simp only [serviceAt,through]
  exact ⟨path,later path safe,charged⟩

#print axioms First.covered
#print axioms replayed
end Interrupt.Restart
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
