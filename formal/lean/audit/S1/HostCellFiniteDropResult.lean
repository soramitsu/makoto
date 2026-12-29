import HostCellFiniteDropRun

/-! Reconstruct the initial heap only from a pool with both handles
    in the parent and the worker finished. The interpreter then reads
    the sequence of commands from the live parent itself. -/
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

def inspect (name : Nat → Nat) (r : Table) : Option Live := do
  guard (name 1 != name 2 && r.tasks.next == 3 && r.cells.next == 3 && (r.tasks.read 0).isNone)
  let some (.live 10 q) := r.tasks.read 1 | none
  let some (.done 14 value) := r.tasks.read 2 | none
  guard (value == Raw.Full.unit && Retire.parentSlots q.aux)
  let some ⟨.mutex,2,mu⟩ := r.cells.read 1 | none
  let some ⟨.atomic,3,count⟩ := r.cells.read 2 | none
  guard (mu == EchoLock.stats 0 0 && count == EchoCounter.word 1)
  return beginAt name r q

def execute (p : Schema.Program) (b : Raw.Budget) (f : Func) (name : Nat → Nat)
    (r : Table) : Option (Live × Ctrl × Raw.Full.Value) := do
  let start ← inspect name r
  let first ← move p b f name start
  let second ← move p b f name first
  let final ← move p b f name second
  let (c,v) ← finish p b final
  return (final,c,v)

theorem readBack (old : Cleared p name r q) (ne : name 1 ≠ name 2) :
    inspect name r = some (beginAt name r q) := by
  have count := old.counter
  unfold Again.Count at count
  have blank := old.rest 0 (by decide) (by decide)
  have slots : Retire.parentSlots fixed = true := by decide
  simp [inspect,guard,ne,old.resident.tasks,old.resident.cells,blank,old.parent,
    old.worker,old.frame,slots,old.resident.mutex,count]

structure Finished (p : Schema.Program) (b : Raw.Budget) (f : Func) (name : Nat → Nat)
    (r : Table) (q : Start) (last : Ctrl) : Prop where
  original : Cleared p name r q
  steps : Run p b f name r q last
  executed : execute p b f name r = some (vacant b p name r q,last,number 0 .U8)
  afterOne : Aligned (owners name) (counterGone b p name r q).heap
    (table r (counterGone b p name r q)).tasks
  held : (counterGone b p name r q).cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩
  gone : (counterGone b p name r q).cells.read 2 = none
  final : Aligned (owners name) (vacant b p name r q).heap (table r (vacant b p name r q)).tasks
  empty : ∀ i, (vacant b p name r q).cells.read i = none
  cursor : (vacant b p name r q).cells.next = r.cells.next
  released : (vacant b p name r q).heap.data.store.retired = Owners.pair name
  worker : (table r (vacant b p name r q)).tasks.read 2 = some (.done 14 Raw.Full.unit)

theorem finished (old : Cleared p name r q) (ne : name 1 ≠ name 2)
    (ok : Ending.EndedAt b p f q last) (ran : Moves b p q last) :
    Finished p b f name r q last := by
  have work := advances old ok ran
  have holds := afterEach (b := b) old
  refine ⟨old,work,?_,holds.1,old.resident.mutex,rfl,holds.2,old.erased.empty,
    old.erased.cursor,old.released.retired,old.worker⟩
  simp only [execute,readBack old ne,Option.bind_eq_bind,Option.bind_some,work.leave,
    work.counter,work.mutex,work.exit]
  rfl

#print axioms readBack
#print axioms finished

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Joint
