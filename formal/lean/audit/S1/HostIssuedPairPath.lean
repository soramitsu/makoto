import HostIssuedPairWorkers

/-! Use the existing worker proof on the very same prefix to
    recover the active frame. No bound on issue count, worker lifetime
    or interleaving depth enters the wrapper induction. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept Mutex.Accept.Continuous
open Mutex.Accept.WorkerTurn (Config Mem)
open Workers.Frames
open Duration.IssuedPair
namespace Wrappers

variable {p : Schema.Program} {worker caller : Raw.Budget} {q v w : Mutex.Start} {f : Func}
    {n i j tag level minimum slice : Nat} {r t : Mutex.Table} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs} {o : Heap.Oracle}
def Inspected : PoolState emptyObs → Prop
  | .running r => ∀ i, i ≠ 1 → Tracked (r.tasks.read i)
  | _ => True

theorem observed (law : Rules p worker m) (birth : ∀ q, Supplies (m.dispatch q))
    (safe : Workers.Frames.Safe m q) {x : PoolState emptyObs}
    (path : Tasks.Reachable m (Tasks.initial 10 q) x) : Inspected x := by
  induction path with
  | refl =>
    intro j away
    simp [Tasks.Table.empty,Tasks.Table.push,Tasks.Table.put,away,Tracked]
  | @step u z prior step ih =>
    have workers := Workers.Frames.all law safe prior
    cases step with
    | @schedule r i tag actor out live fire =>
      cases z with
      | running t =>
        intro j away
        by_cases selected : j = i
        · subst j
          have row := workers i away
          rw [live] at row
          obtain ⟨rfl,checked⟩ := row
          exact retained (advanced law checked fire)
        exact unchanged (ih j away) (birth _) selected fire
      | fault | exit => trivial

def Whole (m : Mutex.Machine) (v : Mutex.Start) :=
  ∀ r, Tasks.Reachable m (Tasks.initial 10 v) (.running r) →
    ∀ i, i ≠ 1 → ∀ tag w, r.tasks.read i = some (.live tag w) → Owns w

theorem protect (code : Duration.layout p = true) (entry : Duration.clearEntry p = true) :
    let m := Workers.Frames.system p service level minimum slice worker caller o
    Workers.Frames.Safe m q → Whole m q := by
  intro m safe t reach i other tag w slot
  have ok := observed (Workers.Frames.source code entry) system safe reach i other
  rw [slot] at ok
  exact ok

#print axioms observed
#print axioms protect
end Wrappers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
