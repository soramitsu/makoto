import HostMixedShutdownDrainLimit
import HostMixedShutdownJointContinuation

/-! A rank on the listener alone need only decrease when slot 1
    moves and the resulting state is outside the final loop.
    Worker turns preserve this rank even when delivering a wake. -/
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

namespace Drain
open Listener.Positive (codes)
variable {f : Func} {body : Raw.Block} {z : Shutdown.Spans} {fd : Int} {cap total i n : Nat}
    {j u : Signal.Joint} {now : Nat} {k : Signal.Choice} {yes : Bool} {w : Mutex.Start}
    {xs : List Nat} {ks : List Turn}

variable {prior : List Turn} {added : Nat} {rank : Mutex.Start → Nat}

def score (rank : Mutex.Start → Nat) (j : Signal.Joint) :=
  match j.pool.tasks.read 1 with
  | some (.live 10 w) => rank w
  | _ => 0

theorem backgroundScore {d : Raw.Budget} (rank : Mutex.Start → Nat)
    (rows : Rounds.Roster j.pool) (ev : Signal.Event p worker d m j k u)
    (off : Signal.slot k ≠ 1) : score rank u = score rank j := by
  obtain ⟨v,live⟩ := rows.parent
  cases ev with
  | select same _ _ fire =>
    obtain ⟨_,keep|⟨_,_,_,bad⟩⟩ := Duration.frame rows.cursor (Ne.symm off) fire
    · simp only [score,keep]
    rw [live] at bad
    cases bad
  | signal notice =>
    rw [score,notice.after]
    simp [Signal.done,Tasks.Table.put,Ne.symm notice.worker,score]
  | park | wake => exact False.elim (off rfl)

def Descends (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (v : Mutex.Start) (rank : Mutex.Start → Nat) : Prop :=
  ∀ prior j added now k u, replay p level minimum slice worker m (Signal.fresh v) prior =
      some (j,added) →
    step p level minimum slice worker m j now k = some u → Signal.slot k = 1 →
    ¬ Settled p u → score rank u < score rank j

theorem prefixRank (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (wide : 4 ≤ slice)
    (reduce : Descends p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) v rank)
    (start : replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o)
      (Signal.fresh v) prior = some (j,added))
    (hit : replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) j ks = some (u,n))
    (absent : ¬ Settled p u) :
    ¬ Settled p j ∧ (ks.map slot).count 1 + score rank u ≤ score rank j := by
  let m := PoolCounter.installed p service level minimum slice worker caller o
  induction ks generalizing j prior added n with
  | nil =>
    cases hit
    exact ⟨absent,by simp⟩
  | cons head ks ih =>
    obtain ⟨now,k⟩ := head
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨t,take,_,cost,rest,rfl,rfl⟩ := hit
    have one : replay p level minimum slice worker m j [(now,k)] =
        some (t,increments m j (route j now k)) := by
      simp only [replay,show step p level minimum slice worker m j now k = _ from take,
        Option.bind_eq_bind,Option.bind_some]
      rfl
    obtain ⟨still,less⟩ := ih (replayJoined start one) rest
    have paid := ((recorded installed start).paid (rules code entry) (Signal.initial p worker v)).1
    refine ⟨fun h => still (h.kept wide code entry paid take),?_⟩
    by_cases main : Signal.slot k = 1
    · have down := reduce _ _ _ _ _ _ start take main still
      simp only [List.map_cons,List.count_cons,show slot (now,k) = 1 from main,beq_self_eq_true,
        if_true]
      omega
    have same := backgroundScore rank paid.rows (moved take installed)
      (by rw [routeSlot]; exact main)
    rw [List.map_cons,List.count_cons_of_ne (show slot (now,k) ≠ 1 from main),← same]
    exact less

#print axioms backgroundScore
#print axioms prefixRank
end Drain
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
