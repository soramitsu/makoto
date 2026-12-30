import HostMixedShutdownDrainRank

/-! Split a successful replay at a prescribed listener count.
    The prefix pays for every worker it has launched. Credit
    already spent on this prefix is unavailable in the suffix. -/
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

variable {rank : Mutex.Start → Nat} {added : Nat}

def ByTurn (p : Schema.Program) (level minimum slice : Nat) (worker : Raw.Budget)
    (m : Mutex.Machine) (v : Mutex.Start) (n : Nat) : Prop :=
  ∀ ks j added, replay p level minimum slice worker m (Signal.fresh v) ks = some (j,added) →
    (ks.map slot).count 1 = n → Settled p j

theorem byRank (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (wide : 4 ≤ slice)
    (reduce : Descends p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) v rank) :
    ByTurn p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) v (rank v + 1) := by
  intro ks u n hit turns
  apply Classical.byContradiction
  intro absent
  have start : replay p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o)
      (Signal.fresh v) [] = some (Signal.fresh v,0) := rfl
  have low := (prefixRank code entry wide reduce start hit absent).2
  change (ks.map slot).count 1 + score rank u ≤ rank v at low
  omega

theorem splitAtTurn (hit : replay p level minimum slice worker m j ks = some (u,added))
    (enough : n ≤ (ks.map slot).count 1) :
    ∃ front back t a b, ks = front ++ back ∧ (front.map slot).count 1 = n ∧
      replay p level minimum slice worker m j front = some (t,a) ∧
      replay p level minimum slice worker m t back = some (u,b) ∧ added = a + b := by
  induction ks generalizing j added n with
  | nil =>
    cases hit
    exact ⟨[],[],_,0,0,rfl,(Nat.eq_zero_of_le_zero enough).symm,rfl,rfl,rfl⟩
  | cons head ks ih =>
    cases n with
    | zero => exact ⟨[],_,_,0,added,rfl,rfl,rfl,hit,(Nat.zero_add _).symm⟩
    | succ n =>
      obtain ⟨now,k⟩ := head
      simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨v,first,_,cost,rest,rfl,rfl⟩ := hit
      let c := [slot (now,k)].count 1
      have small : c ≤ 1 := List.count_le_length
      have more : n + 1 ≤ c + (ks.map slot).count 1 := by
        rw [← List.count_append]
        exact enough
      obtain ⟨front,back,t,a,b,rfl,count,again,last,rfl⟩ :=
        ih (n := n + 1 - c) rest (by omega)
      have one : replay p level minimum slice worker m j [(now,k)] =
          some (v,increments m j (route j now k)) := by
        simp only [replay,first,Option.bind_eq_bind,Option.bind_some]
        rfl
      refine ⟨[(now,k)] ++ front,back,t,_,b,rfl,?_,replayJoined one again,last,
        (Nat.add_assoc _ _ _).symm⟩
      rw [List.map_append,List.count_append,count]
      exact Nat.add_sub_of_le (by omega : c ≤ n+1)

#print axioms byRank
#print axioms splitAtTurn
end Drain
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
