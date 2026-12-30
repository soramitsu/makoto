import HostMixedShutdownPassageBalanceStep

/-! Lift the conservation law to every finite replay.
    Registration and signaling obligations are imposed only
    at successful births, including any after a failed fork. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}

structure State (p : Schema.Program) (worker : Raw.Budget) (slice : Nat)
    (m : Mutex.Machine) (j : Signal.Joint) : Prop where
  paid : ∃ xs, Signal.Paid p worker j.pool xs
  valid : PoolCounter.Valid j.pool
  alive : j.main.cancelled = false
  progress : ∀ n, Point p worker slice m j n

theorem State.advance (h : State p worker slice system j)
    (law : Duration.ListenerRules p worker system) (wide : 4 ≤ slice)
    (hit : step p level minimum slice worker system j now k = some u)
    (forks : Forks p worker slice system j u) :
    State p worker slice system u ∧ Workers.Birth p worker system j u := by
  obtain ⟨xs,paid⟩ := h.paid
  have ev := event hit
  have progress := fun n => (h.progress (n+1)).advance wide law paid h.valid h.alive
    (k := Joint.route j now k) hit forks
  refine ⟨⟨⟨_,(ev.paid law paid).1⟩,?_,(Drain.cancellation ev).trans h.alive,
    fun n => (progress n).1⟩,(progress 0).2⟩
  obtain ⟨_,cell⟩ := h.valid
  exact ⟨_,countEvent ev PoolCounter.resuming cell⟩

theorem State.reached (h : State p worker slice system j)
    (law : Duration.ListenerRules p worker system) (wide : 4 ≤ slice)
    (ok : Successful p level minimum slice worker system j)
    (hit : replay p level minimum slice worker system j ks = some (u,added)) :
    State p worker slice system u := by
  induction ks generalizing j added with
  | nil => cases hit; exact h
  | cons pair ks ih =>
    obtain ⟨now,k⟩ := pair
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨t,first,_,cost,last,rfl,rfl⟩ := hit
    have one : replay p level minimum slice worker system j [(now,k)] =
        some (t,increments system j (Joint.route j now k)) := by simp [replay,first]
    have next := (h.advance law wide first (ok [] _ 0 rfl _ _ _ first)).1
    exact ih next (fun _ _ _ path => ok _ _ _ (replayJoined one path)) last

theorem State.accounts (h : State p worker slice system j)
    (law : Duration.ListenerRules p worker system) (wide : 4 ≤ slice)
    (ok : Successful p level minimum slice worker system j) :
    Workers.Grants p level minimum slice worker system j ∧
      Accounting p level minimum slice worker system j := by
  constructor
  · intro ks u added hit now k t first
    exact ((h.reached law wide ok hit).advance law wide first
      (ok ks u added hit now k t first)).2
  intro ks u added hit
  have current := h.reached law wide ok hit
  obtain ⟨_,paid⟩ := current.paid
  exact (current.progress 0).records paid current.alive

#print axioms State.advance
#print axioms State.reached
#print axioms State.accounts
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
