import HostTaskRoundLockStep
import HostMixedShutdownPassagePublished
import HostWorkerSharedTwoTurns
import HostWorkerJointListening

/-! A scheduled record update preserves the valid stats cell.
    Carry it across every turn, including counter loads and wakeups. -/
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


def GoodStats (r : Mutex.Table) := ∃ rx tx, Rounds.Statistics r rx tx

theorem GoodStats.fire (inv : GoodStats r) (law : PoolCounter.Law m)
    (origin : Signal.Origins p worker m)
    (hit : Tasks.Fire m r i tag (m.dispatch w) (.running t)) : GoodStats t := by
  obtain ⟨rx,tx,stats⟩ := inv
  rcases law.allowed w with permitted|⟨f,load⟩
  · obtain ⟨x,y,h,_⟩ := Rounds.statsFire (origin w) permitted hit stats
    exact ⟨x,y,h⟩
  rw [load] at hit
  cases hit
  exact ⟨rx,tx,stats.fresh,by simp [Tasks.Pool.replaceCell,Tasks.Table.put,Tasks.Pool.resume,stats.cell],stats.valid⟩

theorem GoodStats.keep (inv : GoodStats r) (eq : t.cells = r.cells) : GoodStats t := by
  obtain ⟨rx,tx,stats⟩ := inv
  exact ⟨rx,tx,by rw [eq];exact stats.fresh,by rw [eq];exact stats.cell,stats.valid⟩

theorem GoodStats.event (inv : GoodStats j.pool) (law : PoolCounter.Law m)
    (origin : Signal.Origins p worker m) (ev : Signal.Event p worker d m j k u) :
    GoodStats u.pool := by
  cases ev with
  | select _ _ _ fire => exact inv.fire law origin fire
  | signal notice =>
    rw [notice.after]
    exact inv.keep rfl
  | park _ slept => cases slept <;> exact inv.keep rfl
  | wake => exact inv.keep rfl

#print axioms GoodStats.fire
#print axioms GoodStats.keep
#print axioms GoodStats.event
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
