import HostMixedShutdownJointExit

/-! A sufficient sample is already stored at site 69. Workers may run before the comparison without changing that sample or its decision. -/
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

structure Decided (p : Schema.Program) (level minimum slice : Nat) (m : Mutex.Machine)
    (j : Signal.Joint) (a w : Mutex.Start) : Prop where
  loaded : j.pool.tasks.read 1 = some (.live 10 a)
  site : Again.atPC a = 69
  turn : m.dispatch a = .next w
  final : Final p level minimum slice m (withParent j w) w

theorem Decided.retiring (h : Decided p level minimum slice m j a w) (worker : Raw.Budget) :
    Decided p level minimum slice (Signal.retiring p worker m) j a w := by
  refine ⟨h.loaded,h.site,?_,h.final.retiring worker⟩
  rw [Signal.retiring]
  change Signal.action p worker a (m.dispatch a) = _
  rw [h.turn]
  rfl

theorem Decided.move (h : Decided p level minimum slice m j a w) :
    Tasks.Step m (.running j.pool) (.running (withParent j w).pool) := by
  apply Tasks.Step.schedule h.loaded
  rw [h.turn]
  exact .next

theorem Decided.compare (h : Decided p level minimum slice m j a w)
    (worker : Raw.Budget) (now : Nat) (yes : Bool) :
    step p level minimum slice worker m j now (.select 1 yes) = some (withParent j w) := by
  have other : Again.atPC a ≠ 72 := by rw [h.site]; decide
  have test : Signal.select p worker m j.pool 1 10 a yes = some (j.pool.resume 1 10 w) := by
    rw [Signal.select,h.turn]
    rfl
  exact parent h.loaded h.final.active other test level minimum slice now

theorem Decided.safe (h : Decided p level minimum slice m j a w) :
    Offset.Alone.Safe m (.running j.pool) ↔ Delay.Clean m j.pool := by
  constructor
  · intro safe e path
    exact (safe _ path.reachable).1 e rfl
  intro clean
  have bound : 1 < j.pool.tasks.next := h.final.bound
  exact (FirstPair.consume h.loaded bound h.turn).mpr
    (h.final.safe.mpr (clean.resume h.loaded bound w))

theorem Decided.kept (h : Decided p level minimum slice m j a w)
    (path : Delay (Signal.retiring p worker m) j.pool (.running u.pool))
    (active : Cooperative.Active u.main) : Decided p level minimum slice m u a w := by
  have bound : 1 < j.pool.tasks.next := h.final.bound
  obtain ⟨live,fresh⟩ := path.live h.loaded bound
  refine ⟨live,h.site,h.turn,?_,fresh,active,h.final.site,h.final.noWait,
    h.final.finish,h.final.dispatch⟩
  simp [withParent,Tasks.Pool.resume,Tasks.Table.put]

theorem Decided.delayed (h : Decided p level minimum slice m j a w)
    (law : Signal.Origins p worker m)
    (others : (ks.map Prod.snd).all background = true)
    (hit : replay p level minimum slice worker m j ks = some (u,n)) :
    let r := Signal.retiring p worker m
    Decided p level minimum slice m u a w ∧
      Tasks.Reachable r (.running j.pool) (.running (withParent u w).pool) ∧
      (Delay.Clean r j.pool → Offset.Alone.Safe r (.running (withParent u w).pool)) := by
  intro r
  obtain ⟨path,active⟩ := prefixDelay (j := j) law h.final.active others hit
  have retained := h.kept path active
  have move := (retained.retiring worker).move
  exact ⟨retained,.step path.reachable move,fun clean =>
    later (.step path.reachable move) ((h.retiring worker).safe.mpr clean)⟩

#print axioms Decided.move
#print axioms Decided.compare
#print axioms Decided.safe
#print axioms Decided.delayed
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
