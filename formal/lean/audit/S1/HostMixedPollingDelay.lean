import HostMixedPollingLateSlotsDispatch

/-! Workers may run any finite number of times before the listener
    is next scheduled. A worker cannot remove the live parent or use
    its task id for a new spawn. Include worker faults in the prefix
    test even when the listener never runs. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (time send)
open EchoParent (SetupSpans Spans)
namespace Polling

variable {p : Schema.Program} {f : Func} {m : Mutex.Machine}
    {t r s : Mutex.Table} {v u w child a : Mutex.Start} {st : PoolState emptyObs}
    {i tag : Nat} {act : Mutex.Act}

inductive Delay (m : Mutex.Machine) (t : Mutex.Table) : PoolState emptyObs → Prop where
  | start : Delay m t (.running t)
  | other {s : Mutex.Table} {z : PoolState emptyObs} {i tag : Nat} {q : Mutex.Start}
      (prior : Delay m t (.running s)) (worker : i ≠ 1)
      (live : s.tasks.read i = some (.live tag q))
      (turn : Tasks.Fire m s i tag (m.dispatch q) z) : Delay m t z

namespace Delay

theorem reachable (path : Delay m t st) : Tasks.Reachable m (.running t) st := by
  induction path with
  | start => exact .refl
  | other _ _ live turn ih => exact .step ih (.schedule live turn)

theorem kept (parent : t.tasks.read 1 = some (.live 10 v)) (bound : 1 < t.tasks.next)
    (worker : i ≠ 1) (turn : Tasks.Fire m t i tag act (.running s)) :
    s.tasks.read 1 = some (.live 10 v) ∧ 1 < s.tasks.next := by
  have other := Ne.symm worker
  cases turn with
  | spawnYes =>
    exact ⟨by simp [Tasks.Table.push,Tasks.Table.put,Tasks.Pool.resume,
      Nat.ne_of_lt bound,other,parent],Nat.lt_succ_of_lt bound⟩
  | @join j _ _ _ done =>
    have ne : 1 ≠ j := by
      intro eq
      subst j
      rw [parent] at done
      cases done
    exact ⟨by simp [Tasks.Table.put,Tasks.Pool.resume,ne,other,parent],bound⟩
  | _ =>
    exact ⟨by simp [Tasks.Pool.replaceCell,Tasks.Table.put,Tasks.Pool.resume,other,parent],bound⟩

theorem live (path : Delay m t (.running s)) (parent : t.tasks.read 1 = some (.live 10 v))
    (bound : 1 < t.tasks.next) :
    s.tasks.read 1 = some (.live 10 v) ∧ 1 < s.tasks.next := by
  generalize eq : (Tasks.State.running s : PoolState emptyObs) = z at path
  induction path generalizing s with
  | start => cases eq; exact ⟨parent,bound⟩
  | other prior worker _ turn ih =>
    subst_vars
    obtain ⟨slot,fresh⟩ := ih rfl
    exact kept slot fresh worker turn

theorem split (parent : t.tasks.read 1 = some (.live 10 v)) (bound : 1 < t.tasks.next)
    (path : Tasks.Reachable m (.running t) st) :
    Delay m t st ∨ ∃ s z, Delay m t (.running s) ∧
      Tasks.Fire m s 1 10 (m.dispatch v) z ∧ Tasks.Reachable m z st := by
  induction path with
  | refl => exact .inl .start
  | step _ turn ih =>
    rcases ih with prior | ⟨s,z,h,fire,tail⟩
    · cases turn with
      | @schedule _ i tag q _ slot fire =>
        by_cases worker : i = 1
        · subst i
          rw [(prior.live parent bound).1] at slot
          cases slot
          exact .inr ⟨_,_,prior,fire,.refl⟩
        exact .inl (.other prior worker slot fire)
    exact .inr ⟨s,z,h,fire,.step tail turn⟩

def Clean (m : Mutex.Machine) (t : Mutex.Table) := ∀ e, ¬ Delay m t (.fault e)

theorem enabled (parent : t.tasks.read 1 = some (.live 10 v)) (bound : 1 < t.tasks.next)
    (turn : m.dispatch v = act)
    (runs : ∀ s, Delay m t (.running s) → ∃ z, Tasks.Fire m s 1 10 act z) :
    Offset.Alone.Safe m (.running t) ↔ Clean m t ∧
      ∀ s, Delay m t (.running s) → ∀ z, Tasks.Fire m s 1 10 act z → Offset.Alone.Safe m z := by
  subst act
  constructor
  · intro safe
    refine ⟨fun e h => (safe _ h.reachable).1 e rfl,?_⟩
    intro s path z fire
    exact later (.step path.reachable (.schedule (path.live parent bound).1 fire)) safe
  rintro ⟨clean,go⟩ z path
  rcases split parent bound path with prior | ⟨s,y,prior,fire,tail⟩
  · refine ⟨fun e fault => clean e (fault ▸ prior),?_⟩
    intro s eq
    subst z
    obtain ⟨_,fire⟩ := runs s prior
    exact ⟨_,.schedule (prior.live parent bound).1 fire⟩
  exact go s prior y fire z tail

#print axioms reachable
#print axioms kept
#print axioms live
#print axioms split
#print axioms enabled
end Delay
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
