import HostCellStep
import EchoAtomicRun

/-! Atomic creation at site 18. The counter starts at the literal zero,
    while its identity comes from the live scheduler table. The ordinary
    slot stays empty and the raw handle belongs to the disjoint frame. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q : Node obs}
    {ctrl : Raw.Config Raw.Window} {cell i t counterTag : Nat} {r : Pool obs}
    {m : Driver obs} {out : Tasks.State (Node obs) Raw.Full.Value Raw.Full.Fault}

/-- No allocation bit is consumed by the synchronization primitive. -/
def register (q : Node obs) (ctrl : Raw.Config Raw.Window) (cell : Nat) : Node obs :=
  ⟨ctrl,q.data,setSlot q.aux 13 (some (.atomic cell))⟩

def atomic (p : Schema.Program) (b : Raw.Budget) (q : Node obs) (counterTag : Nat) :
    Option (Action obs) := do
  let ctrl ← advance p b q (.zero 18 13 23)
  guard (hole q 13)
  let (v,_) ← readOperand (store q) (.Const (.Int "0" .U64))
  return .newCell ⟨.atomic,counterTag,v⟩ (register q ctrl)

def created (r : Pool obs) (i t : Nat) (q : Node obs) (ctrl : Raw.Config Raw.Window)
    (counterTag : Nat) : Pool obs :=
  {r.resume i t (register q ctrl r.cells.next) with
    cells := r.cells.push ⟨.atomic,counterTag,EchoCounter.word 0⟩}

theorem atomicOk (step : advance p b q (.zero 18 13 23) = some ctrl)
    (free : hole q 13 = true) (counterTag : Nat) :
    atomic p b q counterTag =
      some (.newCell ⟨.atomic,counterTag,EchoCounter.word 0⟩ (register q ctrl)) := by
  have zero : Raw.Full.constant (.Int "0" .U64) = some (EchoCounter.word 0) := by cbv
  simp [atomic,step,free,guard,readOperand,zero]

theorem atomicExact {act : Action obs} (ok : atomic p b q counterTag = some act) :
    ∃ ctrl, advance p b q (.zero 18 13 23) = some ctrl ∧ hole q 13 = true ∧
      act = .newCell ⟨.atomic,counterTag,EchoCounter.word 0⟩ (register q ctrl) := by
  have actual := ok
  simp only [atomic,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded] at ok
  obtain ⟨ctrl,step,_,free,_⟩ := ok
  exact ⟨ctrl,step,free,Option.some.inj (actual.symm.trans (atomicOk step free counterTag))⟩

theorem registered (before : Separate q) (free : hole q 13 = true) :
    Separate (register q ctrl cell) := by
  intro j used
  by_cases here : j = 13
  · subst j
    simp only [hole,Bool.and_eq_true,beq_iff_eq] at free
    exact free.1
  · exact before j (by simpa only [register,setSlot,if_neg here] using used)

theorem creates (step : advance p b q (.zero 18 13 23) = some ctrl)
    (free : hole q 13 = true) :
    (∃ act, atomic p b q counterTag = some act ∧ Tasks.Fire m r i t act out) ↔
      out = .running (created r i t q ctrl counterTag) := by
  rw [atomicOk step free]
  constructor
  · rintro ⟨_,eq,fired⟩
    cases eq
    cases fired
    rfl
  · rintro rfl
    exact ⟨_,rfl,.newCell⟩

theorem registry :
    let dest := created r i t q ctrl counterTag
    dest.cells.next = r.cells.next + 1 ∧
    dest.cells.read r.cells.next = some ⟨.atomic,counterTag,EchoCounter.word 0⟩ ∧
    dest.tasks.read i = some (.live t (register q ctrl r.cells.next)) ∧
    (∀ k, k ≠ r.cells.next → dest.cells.read k = r.cells.read k) ∧
    (∀ k, k ≠ i → dest.tasks.read k = r.tasks.read k) := by
  simp [created,Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put]
  exact ⟨fun _ h eq => False.elim (h eq),fun _ h eq => False.elim (h eq)⟩

theorem atomicGoal {spec : Tasks.Spec (Node obs) Raw.Full.Value}
    (typed : spec.cell counterTag = AtomicWords.typed .U64)
    (resume : ∀ cell, spec.frame t (register q ctrl cell)) :
    (Tasks.Action.newCell ⟨.atomic,counterTag,EchoCounter.word 0⟩ (register q ctrl)).goals m spec t :=
  ⟨by rw [typed]; exact ⟨0,rfl,by decide⟩,resume⟩

#print axioms atomicExact
#print axioms registered
#print axioms creates
#print axioms registry
#print axioms atomicGoal
end Makoto.S1.HostLive.StaticFlow.CellStep
