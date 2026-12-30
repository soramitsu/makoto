import HostMixedShutdownJointHeight
import HostMixedShutdownJointBefore

/-! Absence of an infinite timed schedule gives a uniform length
    bound. Readiness at the final clock of every finite replay then
    makes that bound a successful depth of the dynamic search. -/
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

variable {j : Signal.Joint} {xs : List Nat}

theorem heightBound (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs) :
    (∃ n, Height p level minimum slice worker m j n) ↔
      ¬ Infinite p level minimum slice worker m j := by
  constructor
  · rintro ⟨n,bound⟩
    exact bound.stops
  intro stops
  apply Classical.byContradiction
  intro fail
  let Bad := { t : Signal.Joint // (∃ ys, Signal.Paid p worker t.pool ys) ∧
    ¬ ∃ n, Height p level minimum slice worker m t n }
  have extend (s : Bad) :
      ∃ u : Bad, ∃ now k, step p level minimum slice worker m s.val now k = some u.val := by
    obtain ⟨ys,funded⟩ := s.property.1
    obtain ⟨t,now,k,go,bad⟩ := nextEndless origin funded.rows s.property.2
    exact ⟨⟨t,⟨_,((moved go origin).paid law funded).1⟩,bad⟩,now,k,go⟩
  let chain := fun n => Nat.rec (motive := fun _ => Bad)
    ⟨j,⟨xs,paid⟩,fail⟩ (fun _ s => Classical.choose (extend s)) n
  exact stops ⟨fun i => (chain i).val,rfl,fun i => Classical.choose_spec (extend (chain i))⟩

theorem someDepth (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs) :
    (∃ n, complete p level minimum slice worker m n j = true) ↔
      AllReady p level minimum slice worker m j ∧ ¬ Infinite p level minimum slice worker m j := by
  rw [← heightBound origin law paid]
  constructor
  · rintro ⟨n,checked⟩
    have path := (exactBound origin law paid).mp checked
    exact ⟨fun _ _ _ hit => (path _ _ _ hit).2,n,fun _ _ _ hit => (path _ _ _ hit).1⟩
  rintro ⟨all,n,bound⟩
  exact ⟨n,(exactBound origin law paid).mpr fun ks u added hit =>
    ⟨bound ks u added hit,all ks u added hit⟩⟩

theorem allDepths (origin : Signal.Origins p worker m)
    (law : Duration.ListenerRules p worker m) (paid : Signal.Paid p worker j.pool xs) :
    (∃ n, complete p level minimum slice worker m n j = true) ↔
      (∀ n, before p level minimum slice worker m n j = true) ∧
      ¬ Infinite p level minimum slice worker m j := by
  rw [unbounded origin law paid,someDepth origin law paid]

#print axioms heightBound
#print axioms someDepth
#print axioms allDepths
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
