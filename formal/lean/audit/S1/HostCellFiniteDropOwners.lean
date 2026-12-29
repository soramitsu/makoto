import HostCellFiniteReframe

/-! The owner multiset and the live task table agree between the
    two source drops as well as after the last release. -/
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

def clear (q : Start) (c : Ctrl) (i : Nat) : Start :=
  {q with ctrl := c,aux := setSlot q.aux i none}

def oneLeft (b : Raw.Budget) (p : Schema.Program) (q : Start) :=
  clear q (nextAt b p (nextAt b p q.ctrl)) 17

def noRefs (b : Raw.Budget) (p : Schema.Program) (q : Start) :=
  let a := oneLeft b p q
  clear a (nextAt b p a.ctrl) 12

theorem alignedLive {heap : SharedHeap.State}
    (old : Cleared p name r u) (valid : SharedHeap.Good heap)
    (matchRefs : (owners name).stack q = heap.refs) :
    Aligned (owners name) heap (present r q).tasks := by
  have a : (present r q).tasks.read 0 = none := old.rest 0 (by decide) (by decide)
  have b : (present r q).tasks.read 1 = some (.live 10 q) := rfl
  have c : (present r q).tasks.read 2 = some (.done 14 Raw.Full.unit) := old.worker
  have len : (present r q).tasks.next = 3 := old.resident.tasks
  refine ⟨valid,fun i => ?_⟩
  unfold SharedHeap.Schedule.View.count
  rw [len]
  change heap.refs.count i = 0 + ((owners name).ids ((present r q).tasks.read 0)).count i +
    ((owners name).ids ((present r q).tasks.read 1)).count i +
    ((owners name).ids ((present r q).tasks.read 2)).count i
  rw [a,b,c]
  change heap.refs.count i = 0 + ((owners name).stack q).count i + 0
  rw [matchRefs,Nat.zero_add,Nat.add_zero]

theorem afterEach (old : Cleared p name r q) :
    Aligned (owners name) (Retire.afterCounter name) (present r (oneLeft b p q)).tasks ∧
    Aligned (owners name) (Retire.afterMutex name) (present r (noRefs b p q)).tasks := by
  have first := SharedHeap.keptDrop old.owners.good old.released.counter
  have last := SharedHeap.keptDrop first.1 old.released.mutex
  refine ⟨alignedLive old first.1 ?_,alignedLive old last.1 ?_⟩
  · simp only [owners,oneLeft,clear,old.frame]
    rfl
  · simp only [owners,noRefs,oneLeft,clear,old.frame]
    rfl

#print axioms alignedLive
#print axioms afterEach

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Joint
