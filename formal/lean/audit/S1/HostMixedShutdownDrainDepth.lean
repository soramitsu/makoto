import HostMixedShutdownDrainCost

/-! After the listener has entered its final loop, no successful
    replay can exceed the balance. A readiness check at that depth
    therefore covers all finite schedules and rules out infinite ones. -/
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

theorem height (h : Watch p f body z fd cap total j i) (src : Layout p f body z)
    (wide : 4 ≤ slice) (valid : PoolCounter.Valid j.pool)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (prior : Signal.Paid p worker j.pool xs) :
    Height p level minimum slice worker
      (PoolCounter.installed p service level minimum slice worker caller o)
      j (remaining worker j xs i + 1) := by
  intro ks u added hit
  induction ks generalizing j xs added i with
  | nil => exact Nat.zero_lt_succ _
  | cons head ks ih =>
    obtain ⟨now,k⟩ := head
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
    obtain ⟨v,first,_,cost,last,rfl,rfl⟩ := hit
    obtain ⟨paid,counter,a,next,smaller⟩ := decrease h src wide valid code entry prior first
    exact Nat.succ_lt_succ (Nat.lt_of_le_of_lt
      (Nat.le_of_lt_succ (ih next counter paid cost last)) smaller)

theorem checkDepth (h : Watch p f body z fd cap total j i) (src : Layout p f body z)
    (wide : 4 ≤ slice) (valid : PoolCounter.Valid j.pool)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (prior : Signal.Paid p worker j.pool xs) :
    let m := PoolCounter.installed p service level minimum slice worker caller o
    let bound := remaining worker j xs i + 1
    Height p level minimum slice worker m j bound ∧ ¬ Infinite p level minimum slice worker m j ∧
      (complete p level minimum slice worker m bound j = true ↔
        before p level minimum slice worker m bound j = true) ∧
      (complete p level minimum slice worker m bound j = true ↔
        AllReady p level minimum slice worker m j) := by
  intro m bound
  have stop : Height p level minimum slice worker m j bound :=
    height h src wide valid code entry prior
  have law : Duration.ListenerRules p worker m := rules code entry
  refine ⟨stop,stop.stops,?_,?_⟩
  · rw [exactBound installed law prior,exactPrefix installed law prior]
    exact ⟨fun all ks u a hit _ => (all ks u a hit).2,
      fun short ks u a hit => ⟨stop _ _ _ hit,short _ _ _ hit (stop _ _ _ hit)⟩⟩
  rw [exactBound installed law prior]
  exact ⟨fun all ks u a hit => (all ks u a hit).2,
    fun ready ks u a hit => ⟨stop _ _ _ hit,ready _ _ _ hit⟩⟩

#print axioms height
#print axioms checkDepth
end Drain
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
