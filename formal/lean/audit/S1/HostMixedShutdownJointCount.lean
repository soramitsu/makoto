import HostMixedShutdownJointOrigin

/-! The counter records the wrapping increments issued by actual
    task turns. A suspension, signal, wake or retry does not
    contribute an increment. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
variable {p : Schema.Program} {f : Func} {body : Raw.Block} {fd x : Int}
    {cap total level minimum slice : Nat} {worker caller b : Raw.Budget}
    {o : Heap.Oracle} {v w a : Mutex.Start} {m base : Mutex.Machine}
    {t s r : Mutex.Table} {out : PoolState emptyObs}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
open Listener.Positive (codes)
variable {j u : Signal.Joint} {k : Signal.Choice} {now : Nat} {z : Spans}
    {yes : Bool} {value : Raw.Full.Value}

variable {n : Nat} {service : HostBox.Request emptyObs}

def increments (m : Mutex.Machine) (j : Signal.Joint) : Signal.Choice → Nat
  | .select i _ =>
    match j.pool.tasks.read i with
    | some (.live _ v) => PoolCounter.delta (m.dispatch v)
    | _ => 0
  | _ => 0

theorem countEvent (h : Signal.Event p worker b m j k u)
    (law : PoolCounter.Law m) (valid : Rounds.Counter j.pool n) :
    Rounds.Counter u.pool (n + increments m j k) := by
  cases h with
  | select same live free run =>
    simp only [increments,live]
    exact PoolCounter.advance (law.allowed _) law.add run valid
  | signal notice =>
    rw [notice.after]
    exact ⟨valid.fresh,valid.value⟩
  | park checked slept =>
    cases slept <;> exact ⟨valid.fresh,valid.value⟩
  | wake live sent code => exact ⟨valid.fresh,valid.value⟩

theorem count (hit : step p level minimum slice worker
    (PoolCounter.installed p service level minimum slice worker caller o) j now k = some u)
    (valid : Rounds.Counter j.pool n) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    Rounds.Counter u.pool (n + increments m j (route j now k)) :=
  countEvent (event hit) PoolCounter.resuming valid

#print axioms countEvent
#print axioms count
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
