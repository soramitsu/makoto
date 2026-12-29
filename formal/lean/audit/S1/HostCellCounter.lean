import HostCellAtomic
import HostCellPublish

/-! The constructor and fallible wrapper are two distinct scheduler
    selections. The table supplies the cell identity. The wrapper draws
    from the common oracle without spending any Box or Vec stock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q : Node obs}
    {ctrl next : Raw.Config Raw.Window} {cell i t counterTag : Nat} {r : Pool obs}
    {m : Driver obs} {o : Heap.Oracle}

def counterPath (p : Schema.Program) (b : Raw.Budget) (q : Node obs) :
    Option (Raw.Config Raw.Window × Raw.Config Raw.Window) := do
  guard (hole q 13 && hole q 14)
  let ctrl ← advance p b q (.zero 18 13 23)
  let next ← advance p b {q with ctrl} (.take 19 14 33 13)
  return (ctrl,next)

def counterAct (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle)
    (q : Node obs) (counterTag : Nat) : Option (Action obs) :=
  match q.aux 13 with
  | none => atomic p b q counterTag
  | some (.atomic id) =>
    (publish p b o q 19 14 33 13 (EchoShared.counter id counterTag)).map .next
  | _ => none

def counterResult (o : Heap.Oracle) (q : Node obs) (ctrl next : Raw.Config Raw.Window)
    (cell counterTag : Nat) : Node obs :=
  published o (register q ctrl cell) next 14 13 (EchoShared.counter cell counterTag)

theorem counterParts (ok : counterPath p b q = some (ctrl,next)) :
    hole q 13 = true ∧ hole q 14 = true ∧
    advance p b q (.zero 18 13 23) = some ctrl ∧
    ∀ cell, advance p b (register q ctrl cell) (.take 19 14 33 13) = some next := by
  simp only [counterPath,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ok
  obtain ⟨_,⟨x,y⟩,_,step,_,run,rfl,rfl⟩ := ok
  exact ⟨x,y,step,fun _ => run⟩

theorem counterActions (ok : counterPath p b q = some (ctrl,next)) (pos : 0 < cell)
    (o : Heap.Oracle) (counterTag : Nat) :
    let first := register q ctrl cell
    let after := counterResult o q ctrl next cell counterTag
    counterAct p b o q counterTag =
      some (.newCell ⟨.atomic,counterTag,EchoCounter.word 0⟩ (register q ctrl)) ∧
    publish p b o first 19 14 33 13 (EchoShared.counter cell counterTag) = some after ∧
    counterAct p b o first counterTag = some (.next after) := by
  obtain ⟨vacant,dest,step,second⟩ := counterParts ok
  have first := atomicOk step vacant counterTag
  simp only [hole,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at vacant
  have ready : hole (register q ctrl cell) 14 = true := dest
  have hit := publishOk (h := EchoShared.counter cell counterTag) (second cell) ready
    (by simp [register,setSlot,EchoShared.counter,raw]) vacant.1
    (by simp [kind,EchoShared.counter,raw,pos]) o
  refine ⟨by rw [counterAct,vacant.2]; exact first,hit,?_⟩
  change (publish _ _ _ _ _ _ _ _ _).map Tasks.Action.next = _
  rw [hit]
  rfl

theorem counterSlots (ok : counterPath p b q = some (ctrl,next))
    (separate : Separate q) (o : Heap.Oracle) (cell counterTag : Nat) :
    let first := register q ctrl cell
    let after := counterResult o q ctrl next cell counterTag
    Separate first ∧ Separate after ∧ after.ctrl = next ∧
    after.data.host = q.data.host ∧ after.data.stock = q.data.stock ∧
    after.data.next = q.data.next + 1 ∧ after.aux 13 = none ∧
    after.aux 14 = some (.optional (if o q.data.next then some (.shared (.atomic cell)) else none)) ∧
    (∀ j, j ≠ 13 → j ≠ 14 → after.aux j = q.aux j) ∧
    BoxOracle.grants o after.data.next =
      BoxOracle.grants o q.data.next + if o q.data.next then 1 else 0 := by
  obtain ⟨vacant,dest,_⟩ := counterParts ok
  have first := registered (ctrl := ctrl) (cell := cell) separate vacant
  have ready : hole (register q ctrl cell) 14 = true := dest
  refine ⟨first,publishedSeparate first ready,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  intro j x y
  simp [counterResult,published,register,setSlot,x,y]

def counterPool (r : Pool obs) (i t : Nat) (o : Heap.Oracle) (q : Node obs)
    (ctrl next : Raw.Config Raw.Window) (counterTag : Nat) : Pool obs :=
  (created r i t q ctrl counterTag).resume i t
    (counterResult o q ctrl next r.cells.next counterTag)

/-- The surrounding scheduler chooses dispatch at all other sites.
    The two local dispatch equations suffice for a real two-step path. -/
theorem counterSteps (ok : counterPath p b q = some (ctrl,next))
    (selected : r.tasks.read i = some (.live t q)) (fresh : 0 < r.cells.next)
    (one : counterAct p b o q counterTag = some (m.dispatch q))
    (two : counterAct p b o (register q ctrl r.cells.next) counterTag =
      some (m.dispatch (register q ctrl r.cells.next))) :
    let between := created r i t q ctrl counterTag
    let finished := counterPool r i t o q ctrl next counterTag
    Tasks.Step m (.running r) (.running between) ∧
    Tasks.Step m (.running between) (.running finished) ∧
    Tasks.Reachable m (.running r) (.running finished) := by
  obtain ⟨start,_,done⟩ := counterActions ok fresh o counterTag
  have a : Tasks.Step m (.running r) (.running (created r i t q ctrl counterTag)) := by
    apply Tasks.Step.schedule selected
    rw [Option.some.inj (one.symm.trans start)]
    exact .newCell
  have active : (created r i t q ctrl counterTag).tasks.read i =
      some (.live t (register q ctrl r.cells.next)) := registry.2.2.1
  have z : Tasks.Step m (.running (created r i t q ctrl counterTag))
      (.running (counterPool r i t o q ctrl next counterTag)) := by
    apply Tasks.Step.schedule active
    rw [Option.some.inj (two.symm.trans done)]
    exact .next
  exact ⟨a,z,.step (.step .refl a) z⟩

theorem counterCells :
    let finished := counterPool r i t o q ctrl next counterTag
    finished.tasks.read i = some (.live t (counterResult o q ctrl next r.cells.next counterTag)) ∧
    finished.cells.next = r.cells.next + 1 ∧
    finished.cells.read r.cells.next = some ⟨.atomic,counterTag,EchoCounter.word 0⟩ ∧
    (∀ j, j ≠ r.cells.next → finished.cells.read j = r.cells.read j) ∧
    (∀ j, j ≠ i → finished.tasks.read j = r.tasks.read j) := by
  obtain ⟨a,b,_,c,d⟩ := registry (r := r) (i := i) (t := t) (q := q) (ctrl := ctrl)
    (counterTag := counterTag)
  exact ⟨if_pos rfl,a,b,c,fun j h => (if_neg h).trans (d j h)⟩

#print axioms counterActions
#print axioms counterSlots
#print axioms counterSteps
#print axioms counterCells
end Makoto.S1.HostLive.StaticFlow.CellStep
