import HostCellConstructorMake

/-! Issue a fresh cell for any selected task with a valid incoming
    registry. Retain all other tasks and all existing cells. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q : Node obs}
    {i t : Nat} {r : Pool obs} {d : Request}

def driver (p : Schema.Program) (b : Raw.Budget) (rest : Driver obs) : Driver obs where
  dispatch q := match make p b q with
    | some d => .newCell d.cell (registered p b q d)
    | none => rest.dispatch q
  wrap := rest.wrap

def update (p : Schema.Program) (b : Raw.Budget) (q : Node obs) (d : Request)
    (r : Pool obs) (i t : Nat) : Pool obs :=
  {r.resume i t (registered p b q d r.cells.next) with cells := r.cells.push d.cell}

def Registry (p : Schema.Program) (r : Pool obs) := r.cells.Valid (fun _ c => Valid p c)

structure Issued (p : Schema.Program) (b : Raw.Budget) (m : Driver obs) (r : Pool obs)
    (i t : Nat) (q : Node obs) (d : Request) (s : Pool obs) : Prop where
  checked : Ready p b q d
  positive : 0 < r.cells.next
  unused : r.cells.read r.cells.next = none
  step : Tasks.Step m (.running r) (.running s)
  select : ∀ choice, Tasks.Selection.select m r i choice = some s
  current : s.tasks.read i = some (.live t (registered p b q d r.cells.next))
  separate : Separate (registered p b q d r.cells.next)
  prior : ∀ j, j ≠ i → s.tasks.read j = r.tasks.read j
  lookup : s.cells.read r.cells.next = some d.cell
  other : ∀ j, j ≠ r.cells.next → s.cells.read j = r.cells.read j
  fresh : s.cells.next = r.cells.next + 1
  valid : Registry p s

theorem issued (live : r.tasks.read i = some (.live t q))
    (valid : Registry p r) (apart : Separate q) (ok : make p b q = some d)
    (rest : Driver obs) :
    Issued p b (driver p b rest) r i t q d (update p b q d r i t) := by
  have item := prepared ok
  obtain ⟨_,_,_,value⟩ := item.source
  have dispatch : (driver p b rest).dispatch q = .newCell d.cell (registered p b q d) := by
    simp [driver,ok]
  refine ⟨item,valid.1,?_,?_,?_,?_,item.separate apart _,?_,?_,?_,rfl,valid.push value.valid⟩
  · cases found : r.cells.read r.cells.next with
    | none => rfl
    | some x => exact absurd (valid.2 _ _ found).1.2 (Nat.lt_irrefl _)
  · apply Tasks.Step.schedule live
    rw [dispatch]
    exact .newCell
  · intro choice
    simp only [Tasks.Selection.select,live,dispatch]
    rfl
  · simp [update,Tasks.Pool.resume,Tasks.Table.put]
  · intro j ne
    simp [update,Tasks.Pool.resume,Tasks.Table.put,ne]
  · simp [update,Tasks.Table.push,Tasks.Table.put]
  · intro j ne
    simp [update,Tasks.Table.push,Tasks.Table.put,ne]

#print axioms issued

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
