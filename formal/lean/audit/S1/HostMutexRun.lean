import HostMutexMake

/-! Two scheduler transitions for the parent. The first installs a fresh
    registry cell. The second consumes its raw handle for the fallible
    wrapper. The registry retains the cell on either branch. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable {obs : Machine.Obs} {p : Schema.Program} {b : Raw.Budget} {q : Node obs}
  {o : Heap.Oracle} {ctrl : Raw.Config Raw.Window} {d : Change obs}

def driver (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle)
    (rest : Node obs → Action obs) : Driver obs where
  dispatch q := (dispatch p b o q).getD (rest q)
  wrap _ x _ := x

def fresh (r : Pool obs) (d : Change obs) : Pool obs :=
  {r.resume 1 10 (created d r.cells.next) with cells := r.cells.push ⟨.mutex,2,d.value⟩}

def output (r : Pool obs) (d : Change obs) (o : Heap.Oracle) (c : Raw.Config Raw.Window) :=
  published o (created d r.cells.next) c 9 8 (handle r.cells.next)

def issued (r : Pool obs) (d : Change obs) (o : Heap.Oracle) (c : Raw.Config Raw.Window) :=
  (fresh r d).resume 1 10 (output r d o c)

def cell (p : Schema.Program) (v : Tasks.Cell Raw.Full.Value) : Prop :=
  v.kind = .mutex → v.tag = 2 → StatsRefinement.Valid p 2 v.value

def Registry (p : Schema.Program) (r : Pool obs) := r.cells.Valid (fun _ v => cell p v)

structure Pair (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle) (m : Driver obs)
    (r : Pool obs) (q : Node obs) (d : Change obs) (c : Raw.Config Raw.Window) : Prop where
  createdOk : Created p b q d
  first : Tasks.Selection.select m r 1 {} = some (fresh r d)
  second : Tasks.Selection.select m (fresh r d) 1 {} = some (issued r d o c)
  madeCell : Tasks.Step m (.running r) (.running (fresh r d))
  wrappedCell : Tasks.Step m (.running (fresh r d)) (.running (issued r d o c))
  reached : Tasks.Reachable m (.running r) (.running (issued r d o c))
  advanced : advance p b (created d r.cells.next) (.take 13 9 34 8) = some c
  positive : 0 < r.cells.next
  unused : r.cells.read r.cells.next = none
  typed : Registry p (issued r d o c)
  active : (issued r d o c).tasks.read 1 = some (.live 10 (output r d o c))
  stored : (issued r d o c).cells.read r.cells.next = some ⟨.mutex,2,d.value⟩
  oldCells : ∀ i, i ≠ r.cells.next → (issued r d o c).cells.read i = r.cells.read i
  oldTasks : ∀ i, i ≠ 1 → (issued r d o c).tasks.read i = r.tasks.read i
  raw : (created d r.cells.next).aux 8 = some (.mutex r.cells.next)
  kept : Separate (created d r.cells.next)
  distinct : Separate (output r d o c)
  cursor : (output r d o c).data.next = q.data.next + 1
  host : (output r d o c).data.host = d.after.data.host
  stock : (output r d o c).data.stock = q.data.stock
  removed : (output r d o c).aux 8 = none
  allocated : (output r d o c).aux 9 =
    some (.optional (if o q.data.next then some (wrapped (handle r.cells.next)) else none))
  decision : Heap.run o q.data.next (.sharedTryNew (handle r.cells.next)) =
    some (.allocated (give o q.data.next (handle r.cells.next)),(output r d o c).data.next)
  projected : ∀ a, EchoShared.advance o (handle r.cells.next) a
      q.data.next [(8,some (handle r.cells.next))] (.take 13 9 34 8) =
    some ((output r d o c).data.next,.more [(9,give o q.data.next (handle r.cells.next))])

theorem schedule {r : Pool obs} (live : r.tasks.read 1 = some (.live 10 q))
    (valid : Registry p r) (sep : Separate q) (ok : make p b q = some d)
    (step : advance p b (created d r.cells.next) (.take 13 9 34 8) = some ctrl)
    (empty : hole (created d r.cells.next) 9 = true)
    (o : Heap.Oracle) (rest : Node obs → Action obs) :
    Pair p b o (driver p b o rest) r q d ctrl := by
  let m := driver p b o rest
  have opened := made ok
  have makeAction : m.dispatch q = issue d := by simp [m,driver,dispatch,ok]
  have wrapAction : m.dispatch (created d r.cells.next) = .next (output r d o ctrl) := by
    simp [m,driver,(next ok valid.1 step empty o).2,output]
  have slot : (fresh r d).tasks.read 1 = some (.live 10 (created d r.cells.next)) := rfl
  have first : Tasks.Step m (.running r) (.running (fresh r d)) := by
    apply Tasks.Step.schedule live
    rw [makeAction]
    exact .newCell
  have second : Tasks.Step m (.running (fresh r d)) (.running (issued r d o ctrl)) := by
    apply Tasks.Step.schedule slot
    rw [wrapAction]
    exact .next
  have new := opened.separate sep r.cells.next
  have same : d.after.data.next = q.data.next := by
    exact congrArg (fun a => a.data.next) opened.frame
  have counter : (output r d o ctrl).data.next = q.data.next + 1 := congrArg Nat.succ same
  refine ⟨opened,?_,?_,first,second,.step (.step .refl first) second,step,valid.1,?_,?_,rfl,?_,
    ?_,?_,rfl,new,publishedSeparate new empty,counter,rfl,?_,rfl,?_,?_,?_⟩
  · dsimp only [m] at makeAction
    simp only [Tasks.Selection.select,live,makeAction]
    rfl
  · dsimp only [m] at wrapAction
    simp only [Tasks.Selection.select,slot,wrapAction]
    rfl
  · cases found : r.cells.read r.cells.next with
    | none => rfl
    | some x => exact absurd (valid.2 _ _ found).1.2 (Nat.lt_irrefl _)
  · exact valid.push (fun _ _ => opened.ordered)
  · simp [issued,fresh,Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put]
  · intro i ne
    simp [issued,fresh,Tasks.Pool.resume,Tasks.Table.push,Tasks.Table.put,ne]
  · intro i ne
    simp [issued,fresh,Tasks.Pool.resume,Tasks.Table.put,ne]
  · exact congrArg (fun a => a.data.stock) opened.frame
  · simp [output,published,created,setSlot,same]
  · rw [counter]
    exact (allocation _ _ _).1
  · intro a
    rw [counter]
    rfl

#print axioms schedule
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex
