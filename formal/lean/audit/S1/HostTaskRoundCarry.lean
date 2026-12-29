import HostTaskRoundHold

/-! Transfer the worker marker through the actual selected row.
    Untouched rows keep it and a newly published child starts with
    both handles. This uses no constraint on the order of selections. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Cycle (Stamp)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Mutex.Machine} {r t u : Mutex.Table}
    {i j tag : Nat} {q w : Mutex.Start} {s : Stamp}
    {a : HostBox.Request emptyObs} {ds : Schedule}

variable {act : Mutex.Act} {xs : List (Nat × Mutex.Act)} {bs : List UInt8}

theorem Holds.localAction (ok : Holds act) : NoForkOrJoin act := by
  cases act <;> first | trivial | contradiction

theorem Holds.returned (ok : Holds act) (hit : Tasks.Fire m r i tag act (.running t))
    (after : t.tasks.read i = some (.live 14 w)) : OwnsMutex w := by
  cases hit with
  | host | spawnNo | spawnYes | join | intoInner => contradiction
  | finish => simp [Tasks.Table.put] at after
  | next =>
    simp [Tasks.Pool.resume,Tasks.Table.put] at after
    obtain ⟨_,rfl⟩ := after
    exact ok
  | newCell | withLock =>
    simp [Tasks.Pool.resume,Tasks.Pool.replaceCell,Tasks.Table.put] at after
    obtain ⟨_,rfl⟩ := after
    exact ok _
  | @atomic j ty op old found =>
    cases op <;> try contradiction
    simp [Tasks.Pool.resume,Tasks.Pool.replaceCell,Tasks.Table.put,Tasks.Atomic.commit] at after
    obtain ⟨_,rfl⟩ := after
    exact ok old

structure Carrying (r : Mutex.Table) : Prop extends Roster r where
  held : ∀ {i w}, 2 ≤ i → r.tasks.read i = some (.live 14 w) → OwnsMutex w

theorem Carrying.initial (ok : release bs a [] = some (p,r)) : Carrying r := by
  have run := (complete ok).2.1
  have roster := run.workers.roster
  have cursor : r.tasks.next = 2 := run.inventory.1
  refine ⟨roster,?_⟩
  intro i w low live
  have lt := (roster.active live).2.1
  omega

structure PoolOps (p : Schema.Program) (m : Mutex.Machine) : Prop where
  birth : ∀ q, BirthAction p q (m.dispatch q)
  hold : ∀ q, OwnsMutex q → Holds (m.dispatch q)

theorem originalPool : PoolOps p (fullDriver p a) :=
  ⟨fun _ => dispatchBirth,fun _ held => held.dispatch⟩

theorem Carrying.workerOf (ops : PoolOps p m) (h : Carrying r) (live : r.tasks.read i = some (.live tag q))
    (ne : i ≠ 1) : Holds (m.dispatch q) := by
  obtain ⟨pos,_,_,worker⟩ := h.active live
  rw [worker ne] at live
  exact ops.hold _ (h.held (by omega) live)

theorem Carrying.stepOf (ops : PoolOps p m) (h : Carrying r) (live : r.tasks.read i = some (.live tag q))
    (hit : Tasks.Fire m r i tag (m.dispatch q) (.running t)) :
    Carrying t := by
  have delta := mutation (ops.birth _) (h.active live).2.1 hit
  refine ⟨delta.forward h.toRoster live,?_⟩
  intro j w low read
  by_cases same : j = i
  · subst j
    exact (h.workerOf ops live (by omega)).returned hit read
  by_cases fresh : j = r.tasks.next
  · subst j
    rcases delta.next with ⟨_,same⟩ | ⟨_,child,_,_,born,created⟩
    · rw [same,h.empty _ (Nat.le_refl _)] at read
      contradiction
    rw [created] at read
    cases read
    exact ⟨1,born.2.2.1⟩
  rw [delta.kept j same fresh] at read
  exact h.held low read

theorem Log.carryingOf (ops : PoolOps p m) (path : Log m r xs t) (before : Carrying r) : Carrying t := by
  induction path with
  | start => exact before
  | record _ live fire ih => exact ih.stepOf ops live fire

theorem Carrying.worker (h : Carrying r) (live : r.tasks.read i = some (.live tag q))
    (ne : i ≠ 1) : Holds ((fullDriver p a).dispatch q) :=
  h.workerOf originalPool live ne

theorem Carrying.step (h : Carrying r) (live : r.tasks.read i = some (.live tag q))
    (hit : Tasks.Fire (fullDriver p a) r i tag ((fullDriver p a).dispatch q) (.running t)) :
    Carrying t :=
  h.stepOf originalPool live hit

theorem Log.carrying (path : Log (fullDriver p a) r xs t) (before : Carrying r) : Carrying t :=
  path.carryingOf originalPool before

theorem Carrying.later (h : Carrying r)
    (path : Tasks.Reachable (fullDriver p a) (.running r) (.running t)) : Carrying t := by
  obtain ⟨_,log⟩ := logExists path
  exact log.carrying h

#print axioms originalPool
#print axioms Carrying.workerOf
#print axioms Carrying.stepOf
#print axioms Log.carryingOf
#print axioms Holds.localAction
#print axioms Holds.returned
#print axioms Carrying.initial
#print axioms Carrying.worker
#print axioms Carrying.step
#print axioms Log.carrying
#print axioms Carrying.later

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
