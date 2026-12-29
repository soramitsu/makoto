import HostCellConstructorWrap

/-! Both actions use the real selected task. The type table at the
    wrapper site has to recover the tag which is absent from the raw
    handle. The allocation oracle is consulted only at this site. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {obs : Machine.Obs} {q : Node obs}
    {i t id : Nat} {r : Pool obs} {d : Request} {x : Wrap}

def fallback (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle) (rest : Driver obs) :
    Driver obs where
  dispatch q := match wrapper p b q with
    | some x => .next (result p b q x o)
    | none => rest.dispatch q
  wrap := rest.wrap

def machine (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle) (rest : Driver obs) :=
  driver p b (fallback p b o rest)

theorem identified (new : Ready p b q d)
    (step : Verified p b (registered p b q d id) x) (source : x.src = d.atSite.dst) :
    x.cell = ticket d id := by
  obtain ⟨f,g,called,typed⟩ := new.source
  obtain ⟨dest,slot,_,ty⟩ := typed.layout
  obtain ⟨u,_,decl,_,again,_,_,localAt,_,_,fromSlot,_⟩ := step.call
  have same : p.fns[q.data.host.calls.live.fid]? = some u := again.here
  cases Option.some.inj (same.symm.trans called.here)
  rw [source,slot] at localAt
  cases localAt
  have key := Option.some.inj (((new.atSlot id).1).symm.trans (source ▸ step.prior))
  rw [← key] at fromSlot
  have tag := typed.valid.2
  cases kind : d.cell.kind <;> rw [kind] at ty tag
  · rw [ty.1] at fromSlot
    simp only [ticket,kind,raw,handle,Option.some.injEq] at fromSlot ⊢
    exact fromSlot.symm
  · rw [ty.1] at fromSlot
    simp only [ticket,kind,raw,handle,Option.some.injEq,tag.1] at fromSlot ⊢
    exact fromSlot.symm

def second (p : Schema.Program) (b : Raw.Budget) (q : Node obs) (d : Request)
    (r : Pool obs) (i t : Nat) (x : Wrap) (o : Heap.Oracle) : Pool obs :=
  (update p b q d r i t).resume i t (result p b (registered p b q d r.cells.next) x o)

structure Pair (p : Schema.Program) (b : Raw.Budget) (m : Driver obs) (r : Pool obs)
    (i t : Nat) (q : Node obs) (d : Request) (x : Wrap) (o : Heap.Oracle) : Prop where
  first : Issued p b m r i t q d (update p b q d r i t)
  parsed : make p b q = some d
  packed : wrapper p b (registered p b q d r.cells.next) = some x
  secondCall : Verified p b (registered p b q d r.cells.next) x
  linked : x.cell = ticket d r.cells.next
  step : Tasks.Step m (.running (update p b q d r i t)) (.running (second p b q d r i t x o))
  select : ∀ choice, Tasks.Selection.select m (update p b q d r i t) i choice =
    some (second p b q d r i t x o)
  resident : (second p b q d r i t x o).cells.read x.cell.id = some d.cell
  active : (second p b q d r i t x o).tasks.read i = some
    (.live t (result p b (registered p b q d r.cells.next) x o))
  separate : Separate (result p b (registered p b q d r.cells.next) x o)
  tick : (next p b (registered p b q d r.cells.next)).ticks = q.ctrl.ticks+2
  move : (result p b (registered p b q d r.cells.next) x o).aux d.atSite.dst = none
  reply : (result p b (registered p b q d r.cells.next) x o).aux x.site.dst =
    some (.optional (if o q.data.next then some (wrapped (ticket d r.cells.next)) else none))
  draw : (result p b (registered p b q d r.cells.next) x o).data.next = q.data.next+1

theorem paired (live : r.tasks.read i = some (.live t q))
    (valid : Registry p r) (apart : Separate q) (ok : make p b q = some d)
    (w : wrapper p b (registered p b q d r.cells.next) = some x)
    (arg : x.src = d.atSite.dst) (o : Heap.Oracle) (rest : Driver obs) :
    Pair p b (machine p b o rest) r i t q d x o := by
  let u := registered p b q d r.cells.next
  have item := issued live valid apart ok (fallback p b o rest)
  have nextCall := verified w
  have eq := identified item.checked nextCall arg
  have act : (machine p b o rest).dispatch u = .next (result p b u x o) := by
    simp [machine,driver,u,exclusive nextCall,fallback,w]
  obtain ⟨separate,moved,reply,draw,_⟩ := transferred nextCall item.separate o
  refine ⟨item,ok,w,nextCall,eq,?_,?_,?_,?_,separate,?_,?_,?_,draw⟩
  · apply Tasks.Step.schedule item.current
    rw [act]
    exact .next
  · intro choice
    dsimp only [u] at act
    simp only [Tasks.Selection.select,item.current,act]
    rfl
  · rw [eq]
    exact item.lookup
  · simp [second,Tasks.Pool.resume,Tasks.Table.put]
  · obtain ⟨_,_,call,_⟩ := item.checked.source
    obtain ⟨_,_,_,_,again,_⟩ := nextCall.call
    rw [again.tick]
    exact congrArg Nat.succ call.tick
  · rw [← arg]; exact moved
  · rw [reply,eq]
    rfl

#print axioms identified
#print axioms paired

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor
