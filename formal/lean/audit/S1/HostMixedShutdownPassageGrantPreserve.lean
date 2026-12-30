import HostMixedShutdownPassageGrantEnter

/-! Preserve the worker-or-credit alternative through arbitrary
    interleavings, advancing only the chosen listener or worker.
    A parked state cannot use unspent credit instead of a worker. -/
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

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

theorem Watching.primary (watch : Watching p j) (balance : Counted p j)
    (wide : 4 ≤ slice) (alive : j.main.cancelled = false) (valid : PoolCounter.Valid j.pool)
    (hit : Signal.step p worker budget system j k = some u) (main : Signal.slot k = 1) :
    Watching p u := by
  cases k with
  | select a yes =>
    change a = 1 at main
    subst a
    exact watch.select balance wide valid hit
  | signal a => exact False.elim ((Signal.signalled hit).worker main)
  | park => exact watch.sleep alive wide hit
  | wake => exact watch.wake wide hit

def Supported (p : Schema.Program) (m : Mutex.Machine) (j : Signal.Joint) (n : Nat) :=
  Watching p j ∨ ∃ v, j.pool.tasks.read 1 = some (.live 10 v) ∧ Prefix p m v (n+1)

theorem Supported.awake (h : Supported p m j n) (mode : Mode j) : CanWake j := by
  rcases h with watch|⟨_,slot,front⟩
  · exact watch.awake mode
  intro wait
  rw [(mode.active slot front.away).1] at wait
  contradiction

theorem Supported.preserved (h : Supported p system j (n+1))
    (wide : 4 ≤ slice) (state : ListenerState p worker system j (n+1))
    (balance : Counted p j) (send : Sends system j)
    (hit : step p level minimum slice worker system j now k = some u) :
    Supported p system u n := by
  obtain ⟨xs,paid⟩ := state.charged
  have ev := event hit
  by_cases main : Signal.slot (Joint.route j now k) = 1
  · have go := fun watch => Watching.primary watch balance wide state.alive state.valid
      (k := Joint.route j now k) hit main
    rcases h with watch | ⟨v,live,front⟩
    · exact .inl (go watch)
    rcases enter front live paid.rows.cursor state.valid PoolCounter.resuming ev main with done|later
    · exact .inl (go done)
    exact .inr later
  rcases h with watch | ⟨v,live,front⟩
  · exact .inl (watch.other state.mode paid send ev main)
  exact .inr ⟨_,background live paid.rows.cursor ev main,front.shrink (by omega)⟩

def Accounting (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) :=
  ∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) →
    Counted p u ∧ Sends m u

theorem Accounting.credit (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (wide : 4 ≤ slice) (state : ListenerState p worker system j ks.length)
    (supported : Supported p system j ks.length)
    (records : Accounting p level minimum slice worker system j)
    (hit : replay p level minimum slice worker system j ks = some (u,added)) : CanWake u := by
  induction ks generalizing j added with
  | nil => cases hit; exact supported.awake state.mode
  | cons pair ks ih =>
    obtain ⟨now,k⟩ := pair
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨t,first,_,cost,last,rfl,rfl⟩ := hit
    obtain ⟨balance,send⟩ := records [] _ 0 rfl
    have one : replay p level minimum slice worker system j [(now,k)] =
        some (t,increments system j (Joint.route j now k)) := by simp [replay,first]
    exact ih (state.advance code entry wide first)
      (supported.preserved wide state balance send first)
      (fun _ _ _ path => records _ _ _ (replayJoined one path)) last

#print axioms Watching.primary
#print axioms Supported.awake
#print axioms Supported.preserved
#print axioms Accounting.credit
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
