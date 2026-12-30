import HostMixedShutdownPassageGrantDrain

/-! A single turn of prefix evidence suffices for an enabled
    listener. Preserve one extra turn at every prefix cut. -/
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

theorem ordinary (h : Mode j) (live : j.pool.tasks.read 1 = some (.live 10 v))
    (valid : PoolCounter.Valid j.pool) (wide : 4 ≤ slice)
    (front : Prefix p system v (n+1)) : mainOK v = true := by
  cases front with
  | localStep off next _ => exact moved h live off next
  | launch off start _ => exact spawned h live off start
  | add off charge _ => exact atom h live off valid ⟨_,charge⟩
  | route path =>
    cases path with
    | done src ready late => exact poll h live valid wide src ready late
    | localStep off next _ => exact moved h live off next
    | launch off start _ => exact spawned h live off start
    | add off charge _ => exact atom h live off valid ⟨_,charge⟩

structure ListenerState (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (j : Signal.Joint) (n : Nat) : Prop where
  mode : Mode j
  alive : j.main.cancelled = false
  charged : ∃ xs, Signal.Paid p worker j.pool xs
  valid : PoolCounter.Valid j.pool
  phase : Drain.Settled p j ∨
    ∃ v, j.pool.tasks.read 1 = some (.live 10 v) ∧ Prefix p m v (n+1)

theorem ListenerState.responds (state : ListenerState p worker system j n)
    (live : j.pool.tasks.read 1 = some (.live 10 v)) (wide : 4 ≤ slice) : mainOK v = true := by
  rcases state.phase with done | ⟨_,slot,front⟩
  · exact drain state.mode live wide done
  cases Option.some.inj (slot.symm.trans live)
  exact ordinary state.mode live state.valid wide front

theorem ListenerState.advance (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (wide : 4 ≤ slice) (state : ListenerState p worker system j (n+1))
    (hit : step p level minimum slice worker system j now k = some u) :
    ListenerState p worker system u n := by
  obtain ⟨xs,paid⟩ := state.charged
  have ev := event hit
  have next : PoolCounter.Valid u.pool := by
    obtain ⟨_,cell⟩ := state.valid
    exact ⟨_,countEvent ev PoolCounter.resuming cell⟩
  refine ⟨state.mode.kept paid.rows.cursor ev,(Drain.cancellation ev).trans state.alive,
    ⟨_,(ev.paid (rules code entry) paid).1⟩,next,?_⟩
  rcases state.phase with done | ⟨v,live,front⟩
  · exact .inl (done.kept wide code entry paid hit)
  by_cases main : Signal.slot (Joint.route j now k) = 1
  · rcases front.advance live state.alive paid.rows.cursor state.valid PoolCounter.resuming ev main
      with done|later
    · exact .inl (done.kept wide code entry paid hit)
    exact .inr later
  exact .inr ⟨_,background live paid.rows.cursor ev main,front.shrink (by omega)⟩

#print axioms ordinary
#print axioms ListenerState.responds
#print axioms ListenerState.advance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
