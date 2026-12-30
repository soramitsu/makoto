import HostMixedShutdownDrainCut

/-! A bound on listener turns before shutdown determines an
    explicit global search depth. This bound uses the worker
    budget and launch count, independent of any listener clock. -/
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

def depth (worker : Raw.Budget) (n : Nat) := n + 5 * (n * worker.steps) + 11

theorem brief (h : Watch p f body z fd cap total j i) : i + credit j.main ≤ 10 := by
  obtain ⟨_,v,_,_,phase⟩ := h
  have small : i ≤ 3 := by cases phase <;> decide
  unfold credit
  split <;> split <;> split <;> omega

theorem byTurnHeight (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (wide : 4 ≤ slice)
    (bound : ByTurn p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) v n) :
    Height p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o)
      (Signal.fresh v) (depth worker n) := by
  let m := PoolCounter.installed p service level minimum slice worker caller o
  have law : Duration.ListenerRules p worker m := rules code entry
  intro ks u added hit
  by_cases enough : n ≤ (ks.map slot).count 1
  · obtain ⟨front,back,t,a,b,rfl,count,again,last,rfl⟩ := splitAtTurn hit enough
    obtain ⟨valid,f,body,z,fd,cap,total,i,src,watch⟩ := bound front t a again count
    have run := recorded installed again
    obtain ⟨paid,growth⟩ := run.paid law (Signal.initial p worker v)
    rw [List.nil_append] at paid
    have stop : Height p level minimum slice worker m t
        (remaining worker t (front.map slot) i + 1) :=
      height watch src wide valid code entry paid
    have small := brief watch
    have length := stop back _ _ last
    simp only [remaining,List.length_map,count] at length
    rw [count] at growth
    change t.pool.tasks.next ≤ 2 + n at growth
    have room := Nat.mul_le_mul_right worker.steps (show t.pool.tasks.next - 2 ≤ n by omega)
    have prior := run.total law
    rw [count,Nat.mul_succ] at prior
    rw [List.length_append,depth]
    omega
  have all := (recorded installed hit).total law
  have short := Nat.mul_le_mul_right (worker.steps+1) (Nat.le_of_not_ge enough)
  have upper := Nat.le_trans all short
  rw [Nat.mul_succ] at upper
  unfold depth
  omega

theorem byTurnCheck (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (wide : 4 ≤ slice)
    (bound : ByTurn p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) v n) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    let d := depth worker n
    ¬ Infinite p level minimum slice worker m (Signal.fresh v) ∧
      (complete p level minimum slice worker m d (Signal.fresh v) = true ↔
        before p level minimum slice worker m d (Signal.fresh v) = true) ∧
      (complete p level minimum slice worker m d (Signal.fresh v) = true ↔
        AllReady p level minimum slice worker m (Signal.fresh v)) := by
  intro m d
  have stop := byTurnHeight code entry wide bound
  have law : Duration.ListenerRules p worker m := rules code entry
  have prior : Signal.Paid p worker (Signal.fresh v).pool [] := Signal.initial p worker v
  refine ⟨stop.stops,?_,?_⟩
  · rw [exactBound installed law prior,exactPrefix installed law prior]
    exact ⟨fun all ks u a hit _ => (all ks u a hit).2,
      fun short ks u a hit => ⟨stop _ _ _ hit,short _ _ _ hit (stop _ _ _ hit)⟩⟩
  rw [exactBound installed law prior]
  exact ⟨fun all ks u a hit => (all ks u a hit).2,
    fun ready ks u a hit => ⟨stop _ _ _ hit,ready _ _ _ hit⟩⟩

theorem ranked {rank : Mutex.Start → Nat} (code : Duration.layout p = true)
    (entry : Duration.clearEntry p = true) (wide : 4 ≤ slice)
    (reduce : Descends p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o) v rank) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    let d := depth worker (rank v + 1)
    ¬ Infinite p level minimum slice worker m (Signal.fresh v) ∧
      (complete p level minimum slice worker m d (Signal.fresh v) = true ↔
        AllReady p level minimum slice worker m (Signal.fresh v)) := by
  have result := byTurnCheck code entry wide (byRank code entry wide reduce)
  exact ⟨result.1,result.2.2⟩

#print axioms brief
#print axioms byTurnHeight
#print axioms byTurnCheck
#print axioms ranked
end Drain
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
