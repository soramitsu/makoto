import HostMixedShutdownPassageGrantProgress
import HostMixedShutdownWorkerRun

/-! Decompose readiness along each actual rolling-clock replay.
    The parent always answers. The only remaining progress check
    is that a blocked parent still has a live worker. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
open Interrupt.Restart (First Front Reached)
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
open Listener.Positive (codes)
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

local notation "budget" => clock level minimum slice j
local notation "answered" => Signal.Tree.answered p worker budget m j 1
local notation "mainOK" => Signal.Tree.answered p worker budget system j 1

theorem ListenerState.ready (state : ListenerState p worker system j n) (wide : 4 ≤ slice) :
    Signal.Tree.Ready p worker budget system j ↔
      WorkerAnswers p worker budget system j ∧ CanWake j := by
  obtain ⟨_,paid⟩ := state.charged
  constructor
  · exact fun ready => ⟨fun i tag w _ => ready.1 i tag w,necessary paid ready⟩
  obtain ⟨v,live⟩ := paid.rows.parent
  have listener := state.responds live wide
  rintro ⟨responses,wakes⟩
  constructor
  · intro i tag w slot
    by_cases main : i = 1
    · subst i
      cases Option.some.inj (live.symm.trans slot)
      exact listener
    have pos := (paid.rows.active slot).1
    exact responses i tag w (by omega) slot
  by_cases asleep : j.main.wait = .park none
  · obtain ⟨i,bound,tag,w,slot⟩ := wakes asleep
    exact move (responses i tag w bound slot) (fun _ => by omega)
  exact move listener (fun wait => False.elim (asleep wait))

theorem ListenerState.reached (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (wide : 4 ≤ slice) (state : ListenerState p worker system j ks.length)
    (hit : replay p level minimum slice worker system j ks = some (u,added)) :
    ListenerState p worker system u 0 := by
  induction ks generalizing j added with
  | nil => cases hit;exact state
  | cons pair ks ih =>
    obtain ⟨now,k⟩ := pair
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨t,first,_,cost,last,rfl,rfl⟩ := hit
    exact ih (state.advance code entry wide first) last

def Wakes (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) :=
  ∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) → CanWake u

theorem criterion (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (wide : 4 ≤ slice) (states : ∀ n, ListenerState p worker system j n) :
    AllReady p level minimum slice worker system j ↔
      Workers.Answered p level minimum slice worker system j ∧
      Wakes p level minimum slice worker system j := by
  constructor
  · intro ready
    exact ⟨fun ks u added hit => (((states _).reached code entry wide hit).ready wide |>.mp
      (ready ks u added hit)).1,
      fun ks u added hit => (((states _).reached code entry wide hit).ready wide |>.mp
        (ready ks u added hit)).2⟩
  rintro ⟨workerOk,wakes⟩ ks u added hit
  exact (((states _).reached code entry wide hit).ready wide).mpr
    ⟨workerOk ks u added hit,wakes ks u added hit⟩

#print axioms ListenerState.ready
#print axioms ListenerState.reached
#print axioms criterion
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
