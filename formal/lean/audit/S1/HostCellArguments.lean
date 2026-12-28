import HostCellFork

/-! At the recovered cursor the same two copies and four arguments
    supply the original worker request. Both results update only the
    unoccupied parent task slot and retain the registered handles. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {header launch z : Start}
  {f : Func} {out : Goal.Out}

def prepare (p : Schema.Program) (o : Heap.Oracle) (q : Start) :
    Option (Start × HostSpawn.Request) := do
  let f ← p.fns[10]?
  guard ([31,32,33,34,35].all (hole q))
  let next ← checkPath p q
  let src ← parentSlots q
  let (n,one) ← EchoShared.putCopy o q.data.next 12 31 32 src.slots
  let (m,two) ← EchoShared.putCopy o n 17 33 34 one
  guard (m = q.data.next)
  let r ← HostSpawn.Decoded.request f {src with slots := two} 35 14 EchoParent.captures
  return (next,r)

def request54 := EchoSpawn.request (cells.parent 1 0) (cells.args 1 0)

theorem Arrived.prepared [Goal.Meaning] (h : Arrived p s header launch o)
    (checked : EchoParent.Launch.inspect p = some (f,out)) (path : checkPath p launch = some z) :
    prepare p o launch = some (z,request54) := by
  obtain ⟨snapshot,fork,delivered⟩ := h.links checked
  obtain ⟨u,one,two,_⟩ := fork.clonedArgs o launch.data.next
  have copied : HostSpawn.Decoded.request f {cells.parent 1 0 with slots := (cells.cloned 1 0).slots}
      35 14 EchoParent.captures = some request54 := fork.dispatch delivered.source
  have free := List.all_eq_true.mpr h.holes
  simp [prepare,delivered.source,free,path,snapshot,one,two,copied,guard]

theorem Arrived.caller (h : Arrived p s header launch o) (path : checkPath p launch = some z)
    (j : Option Tasks.TaskId) :
    Separate (back z j) ∧ (back z j).ctrl.ticks = 62 ∧ (back z j).data = launch.data ∧
    (back z j).aux 35 = some (HostSpawn.answer j) ∧
    ∀ i, i ≠ 35 → (back z j).aux i = fixed i := by
  obtain ⟨_,steps,valid,data,slot,elsewhere⟩ := resumed path h.separate j
  refine ⟨valid,steps.trans (congrArg (· + 5) h.atCopy.ticks),data,slot,fun i ne => ?_⟩
  exact (elsewhere i ne).trans (congrFun h.frame i)

#print axioms Arrived.prepared
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept
