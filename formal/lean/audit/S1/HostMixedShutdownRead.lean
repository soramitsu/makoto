import HostMixedShutdownDelay

/-! A load observes the cell at the selected turn. If the cell is unavailable, some other thread must be enabled. -/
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

namespace Delay
variable {value : Raw.Full.Value} {k : Raw.Full.Value → Mutex.Start}

/-- The parent may be disabled by a missing or differently tagged cell. -/
def Pollable (m : Mutex.Machine) (t : Mutex.Table) :=
  (∃ value, t.cells.read 2 = some ⟨.atomic,3,value⟩) ∨
  ∃ i tag q z, i ≠ 1 ∧ t.tasks.read i = some (.live tag q) ∧
    Tasks.Fire m t i tag (m.dispatch q) z

theorem unchanged (slot : t.cells.read 2 = some ⟨.atomic,3,value⟩) (w : Mutex.Start) :
    (t.resume 1 10 w).replaceCell 2 (some ⟨.atomic,3,value⟩) = t.resume 1 10 w := by
  have same : (t.cells.put 2 (some ⟨.atomic,3,value⟩)).read = t.cells.read := by
    funext i
    by_cases eq : i = 2 <;> simp [Tasks.Table.put,eq,slot]
  change (⟨_,⟨t.cells.next,(t.cells.put 2 (some ⟨.atomic,3,value⟩)).read⟩⟩ : Mutex.Table) = _
  rw [same]
  rfl

theorem poll (m : Mutex.Machine) (slot : t.cells.read 2 = some ⟨.atomic,3,value⟩)
    (k : Raw.Full.Value → Mutex.Start) :
    Tasks.Fire m t 1 10 (.atomic 2 3 (.load k)) (.running (t.resume 1 10 (k value))) := by
  have fire : Tasks.Fire m t 1 10 (.atomic 2 3 (.load k))
      (.running ((t.resume 1 10 (k value)).replaceCell 2 (some ⟨.atomic,3,value⟩))) :=
    .atomic slot
  rw [unchanged slot] at fire
  exact fire

theorem safeLoad (live : t.tasks.read 1 = some (.live 10 v)) (bound : 1 < t.tasks.next)
    (turn : m.dispatch v = .atomic 2 3 (.load k)) :
    Offset.Alone.Safe m (.running t) ↔ Clean m t ∧
      ∀ s, Delay m t (.running s) → Pollable m s ∧
        ∀ value, s.cells.read 2 = some ⟨.atomic,3,value⟩ →
          Offset.Alone.Safe m (.running (s.resume 1 10 (k value))) := by
  constructor
  · intro safe
    refine ⟨fun e h => (safe _ h.reachable).1 e rfl,?_⟩
    intro s path
    have parent := (path.live live bound).1
    constructor
    · obtain ⟨z,step⟩ := (safe _ path.reachable).2 s rfl
      cases step with
      | @schedule _ i tag q _ active fire =>
        by_cases eq : i = 1
        · subst i
          rw [parent] at active
          cases active
          rw [turn] at fire
          cases fire with
          | atomic slot => exact .inl ⟨_,slot⟩
        exact .inr ⟨i,tag,q,z,eq,active,fire⟩
    intro value slot
    exact later (.step path.reachable (.schedule parent (by rw [turn]; exact poll m slot k))) safe
  rintro ⟨clean,go⟩ z path
  rcases split live bound path with prior | ⟨s,y,prior,fire,tail⟩
  · refine ⟨fun e fault => clean e (fault ▸ prior),?_⟩
    intro s eq
    subst z
    rcases (go s prior).1 with ⟨value,slot⟩ | ⟨i,tag,q,w,_,active,move⟩
    · exact ⟨_,.schedule (prior.live live bound).1 (by rw [turn]; exact poll m slot k)⟩
    exact ⟨w,.schedule active move⟩
  rw [turn] at fire
  cases fire with
  | @atomic _ _ _ value slot =>
    change Tasks.Reachable m (.running ((s.resume 1 10 (k value)).replaceCell 2
      (some ⟨.atomic,3,value⟩))) z at tail
    rw [unchanged slot] at tail
    exact (go s prior).2 value slot z tail

#print axioms unchanged
#print axioms poll
#print axioms safeLoad
end Delay
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
