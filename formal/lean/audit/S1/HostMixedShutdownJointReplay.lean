import HostMixedShutdownJointCount

/-! Every finite trace uses the current parent's clock and
    records the number of actual wrapping increments. The
    decoded count follows from the events, without a separate
    obligation at the end of each worker prefix. -/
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

variable {service : HostBox.Request emptyObs} {n a₀ : Nat}

abbrev Turn := Nat × Signal.Choice

def replay (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) : Signal.Joint → List Turn → Option (Signal.Joint × Nat)
  | j,[] => some (j,0)
  | j,(now,k)::ks => do
    let u ← step p level minimum slice worker m j now k
    let (last,added) ← replay p level minimum slice worker m u ks
    return (last,increments m j (route j now k) + added)

inductive Run (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) : Signal.Joint → List Turn → Signal.Joint → Nat → Prop where
  | nil (j : Signal.Joint) : Run p level minimum slice worker m j [] j 0
  | cons {j u last : Signal.Joint} {now added : Nat} {k : Signal.Choice} {ks : List Turn}
    (event : Signal.Event p worker (clock level minimum slice j) m j (route j now k) u)
    (rest : Run p level minimum slice worker m u ks last added) :
    Run p level minimum slice worker m j ((now,k)::ks) last (increments m j (route j now k) + added)

variable {ks : List Turn}

theorem recorded (law : Signal.Origins p worker m)
    (hit : replay p level minimum slice worker m j ks = some (u,a₀)) :
    Run p level minimum slice worker m j ks u a₀ := by
  induction ks generalizing j a₀ with
  | nil =>
    cases hit
    exact .nil _
  | cons k ks ih =>
    obtain ⟨now,k⟩ := k
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨v,step,_,added,rest,rfl,rfl⟩ := hit
    exact .cons (moved step law) (ih rest)

theorem Run.counted (run : Run p level minimum slice worker m j ks u a₀)
    (law : PoolCounter.Law m) (initial : Rounds.Counter j.pool n) :
    Rounds.Counter u.pool (n + a₀) := by
  induction run generalizing n with
  | nil => exact initial
  | cons event _ ih =>
    rw [← Nat.add_assoc]
    exact ih (countEvent event law initial)

theorem installedReplay (hit : replay p level minimum slice worker
    (PoolCounter.installed p service level minimum slice worker caller o) j ks = some (u,a₀))
    (initial : Rounds.Counter j.pool n) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    Run p level minimum slice worker m j ks u a₀ ∧ Rounds.Counter u.pool (n + a₀) := by
  have run := recorded installed hit
  exact ⟨run,run.counted PoolCounter.resuming initial⟩

#print axioms recorded
#print axioms Run.counted
#print axioms installedReplay
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
