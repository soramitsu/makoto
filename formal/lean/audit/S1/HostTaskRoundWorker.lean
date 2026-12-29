import HostTaskRoundEntry

/-! Frames for a running worker step. A successful spawn can advance the
    task cursor and a join can reap a different row. Neither is a worker
    move here. Host and lock hypotheses are the machine's real Fire rules. -/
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

def NoForkOrJoin : Mutex.Act → Prop
  | .spawn .. | .join .. => False
  | _ => True

def WorkerRow (r : Mutex.Table) (i tag : Nat) : Prop :=
  (∃ q, r.tasks.read i = some (.live tag q)) ∨ (∃ x, r.tasks.read i = some (.done tag x))

def writeCell (r : Mutex.Table) : Mutex.Act → Option Nat
  | .newCell .. => some r.cells.next
  | .intoInner j .. | .withLock j .. | .atomic j .. => some j
  | _ => none

def CellFrame (act : Mutex.Act) (r t : Mutex.Table) : Prop :=
  (writeCell r act = none → t.cells = r.cells) ∧
  (∀ j, writeCell r act ≠ some j → t.cells.read j = r.cells.read j)

theorem workerFrame {act : Mutex.Act} (permitted : NoForkOrJoin act)
    (hit : Tasks.Fire m r i tag act (.running t)) :
    t.tasks.next = r.tasks.next ∧
    (∀ j, j ≠ i → t.tasks.read j = r.tasks.read j) ∧ WorkerRow t i tag ∧ CellFrame act r t := by
  cases hit <;> try contradiction
  all_goals
    refine ⟨rfl, fun j ne => ?_, ?_, ?_⟩
    · simp [Tasks.Pool.resume,Tasks.Pool.replaceCell,Tasks.Table.put,ne]
    · simp [WorkerRow,Tasks.Pool.resume,Tasks.Pool.replaceCell,Tasks.Table.put]
    · simp [CellFrame,writeCell,Tasks.Pool.resume,Tasks.Pool.replaceCell,
        Tasks.Table.push,Tasks.Table.put] <;>
      intro j ne <;>
      simp [Ne.symm ne]

structure WorkerMove (m : Mutex.Machine) (r t : Mutex.Table) (i : Nat) : Prop where
  other : i ≠ 1
  active : ∃ tag q, r.tasks.read i = some (.live tag q) ∧ NoForkOrJoin (m.dispatch q) ∧
    Tasks.Fire m r i tag (m.dispatch q) (.running t)

theorem workerMove (other : i ≠ 1) (active : r.tasks.read i = some (.live tag q))
    (permitted : NoForkOrJoin (m.dispatch q))
    (fire : Tasks.Fire m r i tag (m.dispatch q) (.running t)) : WorkerMove m r t i :=
  ⟨other,tag,q,active,permitted,fire⟩

theorem WorkerMove.step (h : WorkerMove m r t i) : Tasks.Step m (.running r) (.running t) := by
  obtain ⟨_,_,active,_,hit⟩ := h.active
  exact .schedule active hit

theorem WorkerMove.cursor (h : WorkerMove m r t i) : t.tasks.next = r.tasks.next := by
  obtain ⟨_,_,_,permitted,hit⟩ := h.active
  exact (workerFrame permitted hit).1

theorem WorkerMove.kept (h : WorkerMove m r t i) (j : Nat) (other : j ≠ i) :
    t.tasks.read j = r.tasks.read j := by
  obtain ⟨_,_,_,permitted,hit⟩ := h.active
  exact (workerFrame permitted hit).2.1 j other

theorem WorkerMove.parent (h : WorkerMove m r t i) :
    t.tasks.read 1 = r.tasks.read 1 :=
  h.kept 1 (Ne.symm h.other)

theorem WorkerMove.sync (h : WorkerMove m r t i) (before : synchronized r s = true) :
    synchronized t s = true := by
  simp only [synchronized,h.parent,h.cursor] at before ⊢
  exact before

theorem WorkerMove.result (h : WorkerMove m r t i)
    (live : r.tasks.read i = some (.live tag q)) : WorkerRow t i tag := by
  obtain ⟨_,_,active,permitted,hit⟩ := h.active
  rw [live] at active
  cases active
  exact (workerFrame permitted hit).2.2.1

theorem WorkerMove.cells (h : WorkerMove m r t i)
    (live : r.tasks.read i = some (.live tag q)) : CellFrame (m.dispatch q) r t := by
  obtain ⟨_,_,active,permitted,hit⟩ := h.active
  rw [live] at active
  cases active
  exact (workerFrame permitted hit).2.2.2

theorem WorkerMove.advance (other : i ≠ 1) (live : r.tasks.read i = some (.live tag q))
    (next : m.dispatch q = .next w) :
    WorkerMove m r (r.resume i tag w) i ∧
    (r.resume i tag w).tasks.read i = some (.live tag w) ∧ (r.resume i tag w).cells = r.cells := by
  refine ⟨workerMove other live (by rw [next]; trivial) ?_,?_,rfl⟩
  · rw [next]
    exact .next
  · simp [Tasks.Pool.resume,Tasks.Table.put]

theorem WorkerMove.finish {x : Raw.Full.Value} (other : i ≠ 1)
    (live : r.tasks.read i = some (.live tag q)) (returned : m.dispatch q = .ret x) :
    let t := {r with tasks := r.tasks.put i (some (.done tag x))}
    WorkerMove m r t i ∧ t.tasks.read i = some (.done tag x) ∧ t.cells = r.cells := by
  refine ⟨workerMove other live (by rw [returned]; trivial) ?_,?_,rfl⟩
  · rw [returned]
    exact .finish other
  · simp [Tasks.Table.put]

#print axioms workerFrame
#print axioms workerMove
#print axioms WorkerMove.step
#print axioms WorkerMove.cursor
#print axioms WorkerMove.kept
#print axioms WorkerMove.parent
#print axioms WorkerMove.sync
#print axioms WorkerMove.result
#print axioms WorkerMove.cells
#print axioms WorkerMove.advance
#print axioms WorkerMove.finish

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
