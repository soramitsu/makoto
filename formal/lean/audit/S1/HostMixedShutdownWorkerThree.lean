import HostMixedShutdownWorkerClock
import HostMixedShutdownWorkerLocal

/-! Every successful callback ends in one of three resumptions.
    This bound is independent of both counters and the bytes sent. -/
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

open EchoLock.Record.Clock (Range)
variable {duty : Continuous.Lock} {rx tx x delta : Int} {ticks : Nat}

theorem elapsed (hit : Continuous.inspect p worker n w = some duty)
    (paid : Continuous.Update p worker duty (EchoLock.stats rx tx)
      (EchoLock.Record.recValue rx tx x delta) ticks) : Range ticks := by
  obtain ⟨f,g,fp,gp,shape⟩ := EchoLock.Record.structural (Continuous.reached hit).recognized
  obtain ⟨_,out,ev,rfl,_,_⟩ := paid.proof
  exact EchoLock.Record.Clock.ticks shape ev.execution

theorem three (hit : Continuous.inspect p worker n w = some duty)
    (one : duty.request.id = 1) (go : m.dispatch w = Continuous.dispatch p worker n w)
    (low : Duty p worker m (Continuous.back duty 21))
    (mid : Duty p worker m (Continuous.back duty 22))
    (high : Duty p worker m (Continuous.back duty 23)) :
    Duty p worker m w := by
  apply lock hit one go
  intro rx tx x delta ticks _ paid
  have bounds := elapsed hit paid
  unfold Range at bounds
  have split : ticks = 21 ∨ ticks = 22 ∨ ticks = 23 := by omega
  rcases split with rfl|rfl|rfl
  · exact low
  · exact mid
  · exact high

#print axioms elapsed
#print axioms three
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
