import HostCellFiniteDropOwners

/-! Execute the decoded break and drops on the same parent, heap and
    registry. The source slot determines the wrapper to release. The
    live handle determines which registry entry is now eligible. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Joint
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Retire (Cleared Resident Released Erased aligned afterCounter afterMutex residual)
open Owners (baseTable)
open Mutex.Lifetime.Retire (Cells erase)
open Ending (Ctrl)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {bs : List UInt8} {p : Schema.Program} {f : Func} {s : Chain} {z child g : Start}
    {a u v q w : Start} {r t : Table} {name : Nat → Nat} {b : Raw.Budget} {last : Ctrl}

open Mutex.Lifetime (owners)
open SharedHeap.Schedule (Aligned)
open Ending (here stepAt nextAt)

structure Live where
  parent : Start
  heap : SharedHeap.State
  cells : Cells

def table (r : Table) (x : Live) : Table := {present r x.parent with cells := x.cells}

def handle (cells : Cells) : Option S1.Value → Option Nat
  | some (.shared (.atomic j)) => do
    let some ⟨.atomic,3,_⟩ := cells.read j | none
    return j
  | some (.shared (.mutex j)) => do
    let some ⟨.mutex,2,_⟩ := cells.read j | none
    return j
  | _ => none

def move (p : Schema.Program) (b : Raw.Budget) (f : Func) (name : Nat → Nat)
    (x : Live) : Option Live := do
  let action ← here x.parent.ctrl
  let event := stepAt b p x.parent.ctrl
  guard (event.status == .running)
  match action with
  | .leave => return {x with parent := {x.parent with ctrl := event.state}}
  | .drop _ i =>
    let index ← EchoClose.dropSlot f i
    guard (index == i)
    let j ← handle x.cells (x.parent.aux i)
    let heap ← SharedHeap.drop x.heap i
    let registry ← erase name heap x.cells j
    return ⟨clear x.parent event.state i,heap,registry⟩
  | .success => none

def finish (p : Schema.Program) (b : Raw.Budget) (x : Live) : Option (Ctrl × Raw.Full.Value) := do
  guard (here x.parent.ctrl == some .success && x.heap.refs.isEmpty)
  let .ok ⟨v,_,some value⟩ := HostLive.Machine.perform p x.parent.data.host
      (.Return (some (.Const (.Int "0" .U8)))) | none
  guard (Calls.finish p v.calls value)
  let event := stepAt b p x.parent.ctrl
  guard (event.status == .returned)
  return (event.state,value)

def beginAt (name : Nat → Nat) (r : Table) (q : Start) : Live :=
  ⟨q,baseTable name,r.cells⟩

def left (b : Raw.Budget) (p : Schema.Program) (name : Nat → Nat) (r : Table) (q : Start) : Live :=
  ⟨{q with ctrl := nextAt b p q.ctrl},baseTable name,r.cells⟩

def counterGone (b : Raw.Budget) (p : Schema.Program) (name : Nat → Nat) (r : Table) (q : Start) : Live :=
  ⟨oneLeft b p q,Retire.afterCounter name,r.cells.put 2 none⟩

def vacant (b : Raw.Budget) (p : Schema.Program) (name : Nat → Nat) (r : Table) (q : Start) : Live :=
  ⟨noRefs b p q,Retire.afterMutex name,residual r⟩

structure Moves (b : Raw.Budget) (p : Schema.Program) (q : Start) (last : Ctrl) : Prop where
  leave : (stepAt b p q.ctrl).status = .running
  counter : (stepAt b p (nextAt b p q.ctrl)).status = .running
  mutex : (stepAt b p (oneLeft b p q).ctrl).status = .running
  result : (stepAt b p (noRefs b p q).ctrl).status = .returned
  final : (stepAt b p (noRefs b p q).ctrl).state = last

theorem steps (ok : Ending.releaseAt b p f q = some last) : Moves b p q last := by
  simp only [Ending.releaseAt,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Bool.and_eq_true,beq_iff_eq,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,_,_,one,_,_,_,_,_,two,_,_,_,_,_,three,_,_,_,⟨done,_⟩,rfl⟩ := ok
  exact ⟨one,two,three,done,rfl⟩

#print axioms steps

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Joint
