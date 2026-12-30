import HostMixedShutdownJointFinal
import HostWorkerJointReturn

/-! Bridge a checked zero return to the actual terminal scheduler step, both before and after worker notification projection. -/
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

variable {n : Nat} {ks : List Turn}

structure Exit (p : Schema.Program) (level minimum slice : Nat) (m : Mutex.Machine)
    (j : Signal.Joint) (v : Mutex.Start) : Prop where
  site : Again.atPC v = 71
  checked : Signal.zero p (clock level minimum slice j) m j = true
  ends : Signal.Tree.Ends p (clock level minimum slice j) m j
  result : ∀ out, Tasks.Fire m j.pool 1 10 (m.dispatch v) out ↔
    out = .exit (number 0 .U8)
  safe : Offset.Alone.Safe m (.exit (number 0 .U8))

theorem Final.exit (h : Final p level minimum slice m j v) :
    Exit p level minimum slice m j v := by
  have checked := zero h.parent h.active h.finish h.dispatch
  refine ⟨h.site,checked,Signal.returns checked,?_,exitSafe⟩
  intro out
  rw [h.dispatch]
  exact Listener.Positive.terminal h.finish m j.pool out

theorem Final.retiring (h : Final p level minimum slice m j v) (worker : Raw.Budget) :
    Final p level minimum slice (Signal.retiring p worker m) j v := by
  refine ⟨h.parent,h.bound,h.active,h.site,h.noWait,h.finish,?_⟩
  rw [Signal.retiring]
  change Signal.action p worker v (m.dispatch v) = _
  rw [h.dispatch]
  rfl

theorem Final.safe (h : Final p level minimum slice m j v) :
    Offset.Alone.Safe m (.running j.pool) ↔ Delay.Clean m j.pool :=
  Delay.returning h.parent h.bound h.dispatch

theorem Final.delayedExit (h : Final p level minimum slice m j v)
    (law : Signal.Origins p worker m)
    (hit : replay p level minimum slice worker m j ks = some (u,n)) :
    let r := Signal.retiring p worker m
    (ks.map Prod.snd).all background = true ∧
      Exit p level minimum slice m u v ∧ Exit p level minimum slice r u v ∧
      Tasks.Reachable r (.running j.pool) (.exit (number 0 .U8)) ∧
      (Delay.Clean r j.pool → Offset.Alone.Safe r (.running u.pool)) := by
  intro r
  obtain ⟨others,path,final⟩ := h.replayed law hit
  have last := final.retiring worker
  exact ⟨others,final.exit,last.exit,.step path.reachable last.exit.ends.2.2,
    fun clean => last.safe.mpr (clean.after path)⟩

theorem Final.allPrefixes (h : Final p level minimum slice m j v)
    (law : Signal.Origins p worker m) :
    let r := Signal.retiring p worker m
    Delay.Clean r j.pool ↔ ∀ ks u n, replay p level minimum slice worker m j ks = some (u,n) →
      Exit p level minimum slice m u v ∧ Offset.Alone.Safe r (.running u.pool) := by
  intro r
  constructor
  · intro clean ks u n hit
    have last := h.delayedExit law hit
    exact ⟨last.2.1,last.2.2.2.2 clean⟩
  intro all
  exact (h.retiring worker).safe.mp (all [] j 0 rfl).2

#print axioms Final.exit
#print axioms Final.retiring
#print axioms Final.safe
#print axioms Final.delayedExit
#print axioms Final.allPrefixes
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
