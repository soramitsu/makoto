import HostMixedShutdownJointPaid
import HostMixedShutdownJointPrefix
import HostWorkerJointWait

/-! The balance at the start of a worker stretch includes earlier
    notifications. The next step past that balance must select the
    listener. The claim applies only to successful scheduler traces. -/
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

variable {s j u : Signal.Joint} {n n₀ : Nat} {xs : List Nat} {ks ls : List Turn}

theorem initialPaid (only : Only j.pool v) (cursor : j.pool.tasks.next = 2)
    (p : Schema.Program) (worker : Raw.Budget) : Signal.Paid p worker j.pool [] := by
  refine ⟨⟨by omega,only.2 0 (by decide),⟨v,only.1⟩,?_,?_⟩,rfl,fun _ _ => rfl,?_⟩
  · intro i lo hi
    omega
  · intro i above
    exact only.2 i (by omega)
  intro i lo hi
  omega

theorem Run.workers (run : Run p level minimum slice worker m j ks u n)
    (other : (ks.map Prod.snd).all background = true) :
    (ks.map slot).count 1 = 0 := by
  induction run with
  | nil => rfl
  | @cons j v u now added k ks ev _ ih =>
    simp only [List.map_cons,List.all_cons,Bool.and_eq_true] at other
    have ne : slot (now,k) ≠ 1 := by
      cases k with
      | select i grant => exact bne_iff_ne.mp other.1
      | signal i =>
        change Signal.Event _ _ _ _ _ (.signal i) _ at ev
        cases ev with
        | signal notice => exact notice.worker
      | _ => have := other.1; contradiction
    simp [ne,ih other.2]

theorem interval (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (prior : Signal.Paid p worker j.pool xs)
    (hit : replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) j ks = some (u,n))
    (other : (ks.map Prod.snd).all background = true) :
    ks.length + (xs.length - xs.count 1) ≤ (j.pool.tasks.next-2)*worker.steps := by
  have run := recorded installed hit
  exact run.gap (rules code entry) prior (run.workers other)

theorem selection (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (only : Only s.pool v) (cursor : s.pool.tasks.next = 2)
    (start : replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) s ls = some (j,n₀))
    (hit : replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) j ks = some (u,n))
    (long : Signal.Tree.Finite.allowance worker j (ls.map Prod.snd) ≤ ks.length) :
    1 ∈ ks.map slot := by
  have prior := ((recorded installed start).paid (rules code entry)
    (initialPaid only cursor p worker)).1
  apply Classical.byContradiction
  intro miss
  have bound := (recorded installed hit).gap (rules code entry) prior
    (List.count_eq_zero_of_not_mem miss)
  simp only [Signal.Tree.Finite.allowance,List.length_map,List.map_map] at long
  simp only [List.nil_append,List.length_map] at bound
  change (j.pool.tasks.next-2)*worker.steps - (ls.length - (ls.map slot).count 1) + 1 ≤
    ks.length at long
  omega

#print axioms initialPaid
#print axioms Run.workers
#print axioms interval
#print axioms selection
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
