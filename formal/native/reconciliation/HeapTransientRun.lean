import HeapWatch
import HeapTransientData

/-! A concrete audit of the monitored first SUB instruction. Allocation
addresses are taken from this run. In particular the allocator can move
a temporary during resize, though the final counter grew in place. -/
namespace NiuePay.HeapTransientRun
open HeapTransient HeapTransientData HeapFirst HeapLayout
set_option autoImplicit false
set_option maxRecDepth 80000
set_option maxHeartbeats 100000000

theorem checked : acceptTrace trace = true := by decide +kernel

theorem bound : snapshots trace old new = true := by decide +kernel

/-- Register allocations present on both sides are live at every
intermediate tick, even when temporary storage is recycled. -/
theorem throughout {i j t : Nat} (hi : i < old.count) (hj : j < new.count)
    (same : (row old i).id = (row new j).id) (ht : t ≤ trace.length) :
    Permit trace t (row old i).id (row old i).base (row old i).size :=
  persistent checked bound hi hj same ht

theorem everyResize {i : Nat} (hi : i < trace.length) (op : (event trace i).op = 5) :
    let a := event trace i
    let b := event trace (i+1)
    b.op = 6 ∧ a.id ≠ b.id ∧
    (∀ p n, ¬ Permit trace (i+1) a.id p n ∧ ¬ Permit trace (i+1) b.id p n) ∧
    Permit trace (i+2) b.id b.base b.size :=
  resize checked hi op

/-- Match the counter transitions of the coarser observation log.
The two pre-resize and post-resize IDs refer to the very same bytes. -/
theorem counterChange :
    trace.length = 3890 ∧ trace.count = 2810 ∧
    event trace 3888 = ⟨5,(HeapWatch.read 72).id,HeapFirst.small.base,8,1,0,0,0,0⟩ ∧
    event trace 3889 = ⟨6,(HeapWatch.read 73).id,grown.base,16,1,0,0,0,0⟩ ∧
    (event trace 3888).base = (event trace 3889).base := by decide +kernel

theorem counterGap (p n : Nat) :
    ¬ Permit trace 3889 HeapFirst.small.id p n ∧ ¬ Permit trace 3889 grown.id p n :=
  (everyResize (i := 3888) (by decide) (by decide)).2.2.1 p n

/-- No guard in the isolated trace can use a block after any
retirement of that identity, independent of the requested range. -/
theorem noReturn {i t : Nat} (hi : i < trace.length)
    (op : (event trace i).op = 1 ∨ (event trace i).op = 5) (later : i < t)
    (p n : Nat) : ¬ Permit trace t (event trace i).id p n :=
  expired checked hi op later

#print axioms checked
#print axioms bound
#print axioms throughout
#print axioms everyResize
#print axioms counterChange
#print axioms counterGap
#print axioms noReturn
end NiuePay.HeapTransientRun
