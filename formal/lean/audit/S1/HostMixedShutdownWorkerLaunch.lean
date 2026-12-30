import HostMixedShutdownWorkerRun
import HostMixedShutdownPublicationSelect

/-! The published listener has no outstanding workers. Once their
    local obligations have been proved at grant time, every live
    worker is answered throughout the joint replay. -/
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

variable {body : Raw.Block} {job : Constructor.Request}
    {req : HostBox.Request emptyObs}

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

theorem launch (ok : Passage.checked p worker slice = true)
    (cell : job.cell = ⟨.mutex,2,EchoLock.stats 0 0⟩)
    (grants : Grants p level minimum slice worker system
      (Publication.idle (Counter.launch v job body))) :
    Answered p level minimum slice worker system
      (Publication.idle (Counter.launch v job body)) := by
  simp only [Passage.checked,Bool.and_eq_true] at ok
  have prior : Signal.Paid p worker (Counter.launch v job body) [] := Passage.paid _ _ _
  have valid : PoolCounter.Valid (Counter.launch v job body) := ⟨0,PoolCounter.initial _ _ _⟩
  have stats : GoodStats (Counter.launch v job body) := by
    refine ⟨0,0,?_,?_,?_⟩
    · change 1 < (3:Nat);decide
    · simp [Counter.launch,Tasks.Table.empty,Tasks.Table.push,Tasks.Table.put,cell]
    decide
  apply grants.answers installed PoolCounter.resuming (rules ok.1.2 ok.2) prior stats valid rfl
  intro i lo w slot
  have high := (prior.rows.active slot).2.1
  change i < 2 at high
  omega

#print axioms launch
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
