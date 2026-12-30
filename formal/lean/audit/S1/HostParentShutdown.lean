import HostParentFrame
import HostMixedShutdownDrainLimit

/-! The parent may be testing an old counter load or waiting after
    an interleaved worker turn. In all four shutdown phases it has
    the same two reserved slots and a fully typed ordinary frame. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs)
namespace Parent

variable {p : Schema.Program} {f : Func} {body : Raw.Block} {l : Raw.Loop}
    {fd : Int} {cap n : Nat} {v w : Mutex.Start} {c : Raw.Config Raw.Window}
    {s : Store} {worker : Raw.Budget} {m : Mutex.Machine}

open Mutex.Accept.Continuous
open Shutdown Shutdown.Joint
open Shutdown.Joint.Passage.Frontier.ListenerSteps
variable {j u : Signal.Joint} {z : Shutdown.Spans} {k : Nat}
    {level minimum slice : Nat} {caller : Raw.Budget} {o : Heap.Oracle}
    {service : HostBox.Request emptyObs} {xs : List Nat}

structure Account (p : Schema.Program) (v : Mutex.Start) (fd : Int) (cap n : Nat) : Prop where
  budget : 0 < cap ∧ cap ≤ n ∧ n < 2^64
  stage : ∃ f, Ledger p f v fd cap
  handles : v.aux 12 = some (.shared (.mutex 1)) ∧ v.aux 17 = some (.shared (.atomic 2))
  records : (store v).locals[21]? = some (number (waiter cap) .U64) ∧
    (store v).locals[22]? = some (number n .U64)

theorem account (atStop : Shutdown.Live p f v fd cap n) : Account p v fd cap n := by
  refine ⟨atStop.bounds,⟨f,frame atStop.base atStop.data.toLocal⟩,?_,
    atStop.data.parent,atStop.data.count⟩
  rcases atStop.held with h|h <;> rw [h] <;> exact ⟨rfl,rfl⟩

theorem stopping (phase : Drain.Phase p f body z fd cap n v k) :
    Account p v fd cap n := by
  cases phase with
  | poll h => exact account h.toLive
  | test h => exact account h.toLive
  | park h => exact account h.toLive
  | exit h => exact account h.toLive

theorem watching (phase : Shutdown.Joint.Passage.Frontier.ListenerSteps.Phase p f body z fd cap n j v) :
    Account p v fd cap n := by
  cases phase with
  | poll h => exact account h.toLive
  | test h _ => exact account h.toLive
  | park h _ => exact account h.toLive
  | exit h => exact account h.toLive

def Booked (p : Schema.Program) (j : Signal.Joint) :=
  ∃ v fd cap n, j.pool.tasks.read 1 = some (.live 10 v) ∧
    38 ≤ v.ctrl.ticks ∧ Account p v fd cap n

theorem draining (h : Drain.Settled p j) : Booked p j := by
  obtain ⟨_,_,_,_,fd,cap,n,_,_,_,v,hit,time,phase⟩ := h
  exact ⟨v,fd,cap,n,hit,time,stopping phase⟩

theorem waiting (h : Watching p j) : Booked p j := by
  obtain ⟨_,_,_,fd,cap,n,v,_,hit,time,phase⟩ := h
  exact ⟨v,fd,cap,n,hit,time,watching phase⟩

#print axioms account
#print axioms stopping
#print axioms watching
#print axioms draining
#print axioms waiting
end Parent
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
