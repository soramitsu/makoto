import HostCellFiniteRetirePool
import HostCellRetire
import HostCellWorkerOwners

/-! The worker has returned, so the only remaining wrappers belong
    to the parent. Dropping slot 17 then 12 retires the external names
    in the shared heap. The allocation cursor remains unchanged. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Retire
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Again (mark Phase)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

open SharedHeap
open SharedHeap.Schedule (Aligned)
open SharedHeap.Schedule.Lifetime (Drained)
open Mutex.Lifetime (initialTable owners)
open Mutex.Lifetime.Retire (erase erased Cells)
open Owners (baseTable pair baseGood)

def afterCounter (name : Nat → Nat) :=
  SharedHeap.retire (baseTable name) [name 2] [.active 12 [] ⟨name 1,Raw.Full.unit⟩]

def afterMutex (name : Nat → Nat) :=
  SharedHeap.retire (afterCounter name) [name 1] []

def residual (r : Table) := (r.cells.put 2 none).put 1 none

variable {p : Schema.Program} {r : Table} {q : Start} {name : Nat → Nat}

/-- Count actual resident references, including the result of task 2. -/
theorem aligned (different : name 1 ≠ name 2) (size : r.tasks.next = 3)
    (blank : r.tasks.read 0 = none) (live : r.tasks.read 1 = some (.live 10 q))
    (done : r.tasks.read 2 = some (.done 14 Raw.Full.unit)) (frame : q.aux = fixed) :
    Aligned (owners name) (baseTable name) r.tasks := by
  have refs : (owners name).stack q = pair name := by simp only [owners,frame]; rfl
  refine ⟨baseGood name different,fun id => ?_⟩
  unfold SharedHeap.Schedule.View.count
  rw [size]
  change (pair name).count id = 0 + ((owners name).ids (r.tasks.read 0)).count id +
    ((owners name).ids (r.tasks.read 1)).count id + ((owners name).ids (r.tasks.read 2)).count id
  rw [blank,live,done]
  change (pair name).count id = 0 + ((owners name).stack q).count id + 0
  rw [refs,Nat.zero_add,Nat.add_zero]

structure Released (name : Nat → Nat) : Prop where
  counter : SharedHeap.drop (baseTable name) 17 = some (afterCounter name)
  now : (afterCounter name).refs = [name 1]
  charged : (afterCounter name).data.store.retired = [name 2]
  mutex : SharedHeap.drop (afterCounter name) 12 = some (afterMutex name)
  drained : Drained (baseTable name) (afterMutex name) (pair name)
  vacant : (afterMutex name).cells = []
  retired : (afterMutex name).data.store.retired = pair name
  cursor : (afterMutex name).data.next = (baseTable name).data.next

theorem released (different : name 1 ≠ name 2) : Released name := by
  have a : SharedHeap.drop (baseTable name) 17 = some (afterCounter name) := by cbv
  have b : SharedHeap.drop (afterCounter name) 12 = some (afterMutex name) := by cbv
  have one := keptDrop (baseGood name different) a
  have two := keptDrop one.1 b
  have zero : (afterMutex name).refs = [] := rfl
  refine ⟨a,rfl,rfl,b,⟨⟨one.trans two,?_⟩,zero,SharedHeap.Schedule.Lifetime.emptyRefs zero⟩,
    rfl,rfl,rfl⟩
  intro id
  change 0 + (pair name).count id = (pair name).count id + 0
  simp

structure Erased (name : Nat → Nat) (r : Table) : Prop where
  heldAtomic : erase name (baseTable name) r.cells 2 = none
  heldMutex : erase name (baseTable name) r.cells 1 = none
  counter : erase name (afterCounter name) r.cells 2 = some (r.cells.put 2 none)
  stillHeld : erase name (afterCounter name) (r.cells.put 2 none) 1 = none
  mutex : erase name (afterMutex name) (r.cells.put 2 none) 1 = some (residual r)
  cursor : (residual r).next = r.cells.next
  empty : ∀ i, (residual r).read i = none
  valid : ∀ property, r.cells.Valid property → (residual r).Valid property

theorem erasedBoth (different : name 1 ≠ name 2)
    (res : Resident p r) (atom : Again.Count r 1) : Erased name r := by
  have start : (baseTable name).refs = [name 1,name 2] := rfl
  have done := released different
  unfold Again.Count at atom
  have one : erase name (afterCounter name) r.cells 2 = some (r.cells.put 2 none) := by
    simp [erase,res.cells,atom,done.now,different]
  obtain ⟨_,_,_,_,cursor,lost,kept,valid⟩ := erased one
  have two : erase name (afterMutex name) (r.cells.put 2 none) 1 = some (residual r) := by
    simp [erase,cursor,res.cells,kept 1 (by decide),res.mutex,done.drained.zero,residual]
  obtain ⟨_,_,_,_,last,removed,other,good⟩ := erased two
  refine ⟨by simp [erase,start,different],by simp [erase,start],one,by simp [erase,done.now],two,
    last.trans cursor,?_,fun property ok => good property (valid property ok)⟩
  intro i
  cases read : (residual r).read i with
  | none => rfl
  | some cell =>
    obtain ⟨lo,hi⟩ := ((good _ (valid _ res.typed)).2 i cell read).1
    rw [last,cursor,res.cells] at hi
    have index : i = 1 ∨ i = 2 := by omega
    rcases index with rfl | rfl
    · exact read.symm.trans removed
    · exact read.symm.trans ((other 2 (by decide)).trans lost)

#print axioms aligned
#print axioms released
#print axioms erasedBoth
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Retire
