import HostCellRacePair

/-! The parent can still convert its answer while the worker
    executes the final counter action. Include all interleavings of
    these two actions and the two returns. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Choices Decision
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192

variable {m : Mutex.Machine} {a : Table} {x y z w : Start} {n : Nat}

theorem returns (ready : Ending m a) (room : remainingTurns m a ≤ n) :
    Ends m (n+1) (.running a) := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    refine .progress ready.progress ?_
    intro out step
    have tail := ready.move step
    cases out with
    | running u =>
      have drop := ready.decreases step
      cases n with
      | zero => omega
      | succ n => exact ih n (by omega) tail (by omega)
    | exit => contradiction
    | fault e =>
      change e = .limit at tail
      subst e
      exact .limit

def added (a : Table) (q : Start) :=
  (a.resume 2 14 q).replaceCell 2 (some ⟨.atomic,3,EchoCounter.word 1⟩)

def Increment (m : Mutex.Machine) (w q : Start) :=
  m.dispatch q = .ret Raw.Full.unit ∧
  ∀ a : Table, a.tasks.read 2 = some (.live 14 w) →
    a.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ →
    Picks m a 2 (.running (added a q))

theorem closed {q : Start} (h : Choices.Pair a x w)
    (wait : Waiting m x) (endAt : m.dispatch q = .ret Raw.Full.unit) :
    Ending m (added a q) :=
  ⟨⟨x,h.parent,wait⟩,.inr ⟨q,rfl,endAt⟩,(h.right q).vacant⟩

theorem finishAfter {q : Start} (h : Choices.Pair a x w)
    (stop : m.dispatch x = .fault .limit)
    (zero : a.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩)
    (go : Increment m w q) : Ends m 3 (.running a) := by
  refine pair h (spentParent h stop) (go.2 a h.worker zero) .limit ?_
  refine returns (closed h (.inl stop) go.1) ?_
  have parent : (added a q).tasks.read 1 = some (.live 10 x) := h.parent
  have worker : (added a q).tasks.read 2 = some (.live 14 q) := rfl
  simp [remainingTurns,parent,worker,conversion,stop,returning]

theorem finishBefore {q : Start} (h : Choices.Pair a x w)
    (next : m.dispatch x = .next z) (stop : m.dispatch z = .fault .limit)
    (zero : a.cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩)
    (go : Increment m w q) : Ends m 4 (.running a) := by
  refine pair h (advance h next) (go.2 a h.worker zero) (finishAfter (h.left z) stop zero go) ?_
  refine returns (closed h (.inr ⟨z,next,stop⟩) go.1) ?_
  have parent : (added a q).tasks.read 1 = some (.live 10 x) := h.parent
  have worker : (added a q).tasks.read 2 = some (.live 14 q) := rfl
  simp [remainingTurns,parent,worker,conversion,next,returning]

#print axioms returns
#print axioms finishBefore

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Race
