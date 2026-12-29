import HostCellEntryReplay

/-! Initialize from the original caller. No separately supplied store
    or auxiliary rights can enter the scheduler. Track the names
    consumed before the constructor and the names still in stock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : HostLive.Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

theorem prefixFlow {u : HostBox.Memory obs} {z : Raw.Config Raw.Window}
    (path : Live Raw.machine (engine obs o) p f b n c s z u) :
    BoxOracle.Flow o (HostBox.box s) (HostBox.box u) := by
  induction path with
  | here => exact .refl ..
  | more go _ ih => exact (HostReserve.effectFlow go.1).trans ih

def enter (p : Schema.Program) (a : HostBox.Request obs) : Option (Node obs) := do
  guard (decide (0 < a.budget.depth))
  let f ← p.fns[a.fid]?
  let c ← Raw.beginAt Raw.machine p a.fid
  let t ← Calls.prepare p f a.args
  seek p f a.budget a.oracle a.fuel c (HostBox.start a f t)

structure Opening (p : Schema.Program) (a : HostBox.Request obs) (q : Node obs)
    (f : Func) (c : Raw.Config Raw.Window) (t : Store) : Prop where
  depth : 0 < a.budget.depth
  function : p.fns[a.fid]? = some f
  initial : Raw.beginAt Raw.machine p a.fid = some c
  prepared : Calls.prepare p f a.args = some t
  arrived : Arrives p f a.budget a.oracle a.fuel c (HostBox.start a f t) q

theorem open_iff : enter p a = some q ↔ ∃ f c t, Opening p a q f c t := by
  simp only [enter,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,decide_eq_true_eq]
  constructor
  · rintro ⟨_,depth,f,slot,c,first,t,args,hit⟩
    exact ⟨f,c,t,depth,slot,first,args,found hit⟩
  · rintro ⟨f,c,t,depth,slot,first,args,hit⟩
    exact ⟨(),depth,f,slot,c,first,t,args,exactSearch.mpr hit⟩

theorem Opening.issued (h : Opening p a q f c t) :
    BoxOracle.Flow a.oracle (HostBox.box (HostBox.start a f t)) (HostBox.box q.data) ∧
    0 < q.data.stock.length ∧
    HostReserve.enter p a = .rejected .invalid
      (Raw.Full.place Raw.machine q.ctrl.live.stack) (q.ctrl.ticks+1) := by
  obtain ⟨hit,k,lt,path⟩ := h.arrived
  refine ⟨prefixFlow path,HostReserve.remaining path lt,?_⟩
  simp only [HostReserve.enter,Nat.ne_of_gt h.depth,ite_false,h.function,h.initial,h.prepared]
  exact (replay hit lt path).2.2

#print axioms open_iff
#print axioms Opening.issued

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
