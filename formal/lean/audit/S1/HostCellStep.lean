import HostHeapEntry
import EchoSharedEntry
import EchoSharedTask
import TaskSelection

/-! The ordinary memory and the address-free rights frame are disjoint.
    Only the Core cursor determines the next instruction. A synchronization
    constructor supplies a fresh registry identity. A shared allocation
    consumes the resulting handle and one heap decision. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep
open Schema Raw.Full SharedCells
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure Node (obs : Machine.Obs) where
  ctrl : Raw.Config Raw.Window
  data : HostBox.Memory obs
  aux : Makoto.S1.Frame

abbrev Pool (obs : Machine.Obs) := Tasks.Pool (Node obs) Raw.Full.Value
abbrev Action (obs : Machine.Obs) := Tasks.Action (Node obs) Raw.Full.Value Raw.Full.Fault
abbrev Driver (obs : Machine.Obs) := Tasks.Machine (Node obs) Raw.Full.Value Raw.Full.Fault

variable {obs : Machine.Obs}

def store (q : Node obs) := q.data.host.calls.live.store

def Separate (q : Node obs) : Prop :=
  ∀ i, (q.aux i).isSome = true → (store q).locals[i]? = some Raw.Full.empty

def hole (q : Node obs) (i : Nat) : Bool :=
  (store q).locals[i]? == some Raw.Full.empty && (q.aux i).isNone

def advance (p : Schema.Program) (b : Raw.Budget) (q : Node obs) (op : EchoShared.Op)
    (a : Raw.Advice := {}) : Option (Raw.Config Raw.Window) := do
  let f ← p.fns[10]?
  guard (p.entry == some 10 && EchoShared.entryTypes f && EchoShared.declarations p)
  guard (q.ctrl.live.fid == 10 && q.ctrl.saved.isEmpty && !q.ctrl.live.unlock &&
    q.data.host.calls.live.fid == 10 && q.data.host.calls.saved.isEmpty &&
    q.data.host.calls.live.views.isEmpty && q.data.host.calls.live.back.isEmpty &&
    (store q).tickets.isEmpty && Calls.shape p q.data.host.calls)
  let .block w :: _ := q.ctrl.live.stack | none
  let (stmt,_) ← Raw.machine.fetch w
  guard (EchoShared.instruction stmt == some op && !spent Raw.machine b q.ctrl)
  let e := Raw.step Raw.machine p b a q.ctrl
  guard (e.status == .running)
  return e.state

def kind (site dst callee src : Nat) (h : Handle) (v : Makoto.S1.Value) : Bool :=
  match h.kind,v with
  | .mutex,.mutex i => decide (site = 13 ∧ dst = 9 ∧ callee = 34 ∧ src = 8 ∧
      h.tag = 2 ∧ i = h.id ∧ 0 < i)
  | .atomic,.atomic i => decide (site = 19 ∧ dst = 14 ∧ callee = 33 ∧ src = 13 ∧
      i = h.id ∧ 0 < i)
  | _,_ => false

def published (o : Heap.Oracle) (q : Node obs) (ctrl : Raw.Config Raw.Window)
    (dst src : Nat) (h : Handle) : Node obs :=
  ⟨ctrl,{q.data with next := q.data.next+1},setSlot (setSlot q.aux src none) dst
    (some (.optional (if o q.data.next then some (wrapped h) else none)))⟩

def publish (p : Schema.Program) (b : Raw.Budget) (o : Heap.Oracle) (q : Node obs)
    (site dst callee src : Nat) (h : Handle) : Option (Node obs) := do
  let ctrl ← advance p b q (.take site dst callee src)
  guard (hole q dst && (store q).locals[src]? == some Raw.Full.empty)
  let (v,t) ← Makoto.S1.operand q.aux (.move src)
  guard (kind site dst callee src h v)
  let some (.allocated result,n) := Heap.run o q.data.next (.sharedTryNew v) | none
  return ⟨ctrl,{q.data with next := n},setSlot t dst (some (.optional (result.map .shared)))⟩

end Makoto.S1.HostLive.StaticFlow.CellStep
