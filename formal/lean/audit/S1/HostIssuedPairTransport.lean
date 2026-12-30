import HostIssuedPairPath

/-! Transport only the auxiliary slots. Changing the input
    observation or shifting the allocation cursor cannot introduce
    another reference in one of the observed slots. -/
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
variable {obs target : Machine.Obs} {x : Node obs} {base : Driver obs}
    {other : Driver target} {rename : Node obs → Node target}

open Tasks.Transport (Agrees)

def Exact (m : Driver obs) (v : Node obs) :=
  ∀ r, Tasks.Reachable m (Tasks.initial 10 v) (.running r) →
    ∀ i, i ≠ 1 → ∀ tag w, r.tasks.read i = some (.live tag w) →
      (List.range 48).flatMap (fun j => Mutex.Lifetime.refs (100 + ·) (w.aux j)) = [101,102]

theorem transfer (agree : Agrees rename base other)
    (keep : ∀ q, (rename q).aux = q.aux) :
    (Workers.Frames.Safe other (rename x) ↔ Workers.Frames.Safe base x) ∧
    (Exact other (rename x) ↔ Exact base x) := by
  have init : Tasks.Transport.state rename (Tasks.initial 10 x : PoolState obs) = Tasks.initial 10 (rename x) := by
    simp only [Tasks.initial,Tasks.Transport.state,Tasks.Transport.pool,Tasks.Transport.extendJobs]
    rfl
  unfold Workers.Frames.Safe Exact
  rw [← init]
  refine ⟨not_congr (Tasks.Transport.faults agree .invalid),?_,?_⟩
  · intro ok t path j away tag w slot
    have reached : Tasks.Reachable other (Tasks.Transport.state rename (Tasks.initial 10 x))
        (.running (Tasks.Transport.pool rename t)) :=
      (Tasks.Transport.reached agree).mpr ⟨_,path,rfl⟩
    have found := ok _ reached j away tag (rename w) (Tasks.Transport.live.mpr ⟨_,slot,rfl⟩)
    simpa only [keep] using found
  · intro ok t path j away tag w slot
    obtain ⟨s,reached,eq⟩ := (Tasks.Transport.reached agree).mp path
    cases s with
    | exit | fault => contradiction
    | running r =>
      cases eq
      obtain ⟨z,hit,rfl⟩ := Tasks.Transport.live.mp slot
      rw [keep]
      exact ok _ reached j away tag z hit

theorem shifted {k : Nat} (room : k ≤ x.data.next) :
    let m := Constructor.machine p caller o (Offset.shift k base)
    let localDriver := Constructor.machine p caller (fun i => o (k+i)) base
    (Workers.Frames.Safe m x → Exact m x) ↔
      (Workers.Frames.Safe localDriver (Offset.drop k x) → Exact localDriver (Offset.drop k x)) := by
  have agree := Offset.constructor p caller o (Offset.shifted k base)
  have eq := transfer (x := Offset.drop k x) agree (fun _ => rfl)
  rw [Offset.restore room] at eq
  exact imp_congr eq.1 eq.2

theorem lifted (fixed : Observation.Closed m) :
    let lifted := Constructor.machine p caller o (Observation.lift obs m)
    let plain := Constructor.machine p caller o m
    (Workers.Frames.Safe lifted x → Exact lifted x) ↔
      (Workers.Frames.Safe plain (Observation.node emptyObs x) → Exact plain (Observation.node emptyObs x)) := by
  have agree := Observation.constructor p caller o (Observation.fixed (target := obs) fixed)
  have eq := transfer (x := x) agree (fun _ => rfl)
  exact (imp_congr eq.1 eq.2).symm

#print axioms transfer
#print axioms shifted
#print axioms lifted
end Wrappers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
