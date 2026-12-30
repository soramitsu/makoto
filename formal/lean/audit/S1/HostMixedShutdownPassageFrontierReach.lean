import HostMixedShutdownPassageFrontierStep

/-! Any visit to the park site reached by a finite prefix has
    already entered the verified drain. Worker-only delays charge
    the worker budget and preserve the waiting listener slot. -/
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

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

def SafeParks (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (j : Signal.Joint) :=
  ∀ ks u added, replay p level minimum slice worker m j ks = some (u,added) →
    ∀ w, u.pool.tasks.read 1 = some (.live 10 w) → Again.atPC w = 72 → Drain.Settled p u

theorem Prefix.atPark (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (wide : 4 ≤ slice) (paid : Signal.Paid p worker j.pool xs)
    (running : j.main.cancelled = false) (valid : PoolCounter.Valid j.pool)
    (live : j.pool.tasks.read 1 = some (.live 10 v))
    (h : Prefix p system v ks.length)
    (hit : replay p level minimum slice worker system j ks = some (u,added))
    (atEnd : u.pool.tasks.read 1 = some (.live 10 w)) (pc : Again.atPC w = 72) :
    Drain.Settled p u := by
  induction ks generalizing j xs v added with
  | nil =>
    cases hit
    cases Option.some.inj (live.symm.trans atEnd)
    exact (h.away pc).elim
  | cons head ks ih =>
    obtain ⟨now,k⟩ := head
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨t,first,_,cost,last,rfl,rfl⟩ := hit
    have ev := event first
    have charged := (ev.paid (rules code entry) paid).1
    have active := (Drain.cancellation ev).trans running
    have next : PoolCounter.Valid t.pool := by
      obtain ⟨_,cell⟩ := valid
      exact ⟨_,countEvent ev PoolCounter.resuming cell⟩
    by_cases main : Signal.slot (Joint.route j now k) = 1
    · rcases h.advance live running paid.rows.cursor valid PoolCounter.resuming ev main with
        done | ⟨w,found,after⟩
      · exact settled code entry wide charged (done.kept wide code entry paid first) last
      exact ih charged active next found after last
    have same := background live paid.rows.cursor ev main
    exact ih charged active next same (h.shrink (by simp)) last

theorem safeParks (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (wide : 4 ≤ slice) (paid : Signal.Paid p worker j.pool xs)
    (running : j.main.cancelled = false) (valid : PoolCounter.Valid j.pool)
    (live : j.pool.tasks.read 1 = some (.live 10 v)) (h : ∀ n, Prefix p system v n) :
    SafeParks p level minimum slice worker system j :=
  fun ks _ _ hit _ atEnd pc => Prefix.atPark code entry wide paid running valid live (h ks.length)
    hit atEnd pc

#print axioms Prefix.atPark
#print axioms safeParks
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
