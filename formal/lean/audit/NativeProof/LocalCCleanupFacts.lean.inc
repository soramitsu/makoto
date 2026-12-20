import LocalCAppendRollback
import LocalCDispatchTable

/-!
Only the first two registry entries can be live on the refused first
row. The next nonempty input is always at slot zero, including after
the value has been moved from slot one. The allocation identity and
address still depend on the original input index.
-/
namespace NativeProof.LocalCCleanup
open LocalCFrame (Visible Memory Byte Cell window inside)
open LocalCPrepare (Run Static Same block heap event used count address putRun mapped)
open LocalCMove (Readable)
open LocalCTest (word)
open LocalCAppend (Denied)
open LocalCDispatch (pair image copied separate)
open LocalCInput (descriptor put Write)
open LocalCEvaluation (Policy)

structure State (v : Visible) (m : Memory) (total i : Nat) : Prop where
  s : Static v m
  bound : total ≤ 2
  index : i ≤ total
  row : word v m 6960 8 = some 1
  active : word v m 880 4 = some 1
  live : word v m 864 8 = some (total-i)
  serial : word v m 872 8 = some total
  drops : word v m 6984 8 = some i
  tick : word v m 888 8 = some (total+i)
  slots : ∀ j, j < total-i → Readable m (block j) 36

structure Slot (v : Visible) (m : Memory) (j i n : Nat) : Prop where
  ptr : word v m (block j) 8 = some (heap i)
  size : word v m (block j+8) 8 = some n
  id : word v m (block j+16) 8 = some (i+1)
  bytes : Readable m (heap i) n

structure Vector (v : Visible) (m : Memory) (a i : Nat) (bs : List Byte) : Prop where
  live : Readable m a 24
  ptr : word v m a 8 = some (address i bs)
  cap : word v m (a+16) 8 = some bs.length
  bound : bs.length ≤ 8

structure Start (v : Visible) (m : Memory) (key val : List Byte) : Prop where
  state : State v m (count key val) 0
  pairLive : Readable m 4096 48
  left : Vector v m 4096 0 key
  right : Vector v m 4120 (used 0 key) val
  first : key ≠ [] → Slot v m 0 0 key.length
  second : val ≠ [] → Slot v m (used 0 key) (used 0 key) val.length

variable {v : Visible} {m s u : Memory} {key val bs : List Byte} {a i : Nat}

theorem Vector.after (vec : Vector v m a i bs) (same : Same m u a 24) :
    Vector v u a i bs := by
  have left : Same m u a 8 := fun j hj => same j (by omega)
  have right : Same m u (a+16) 8 := by
    intro j hj
    rw [Nat.add_assoc]
    exact same _ (by omega)
  exact ⟨same.live vec.live,left.wordAt vec.ptr,right.wordAt vec.cap,vec.bound⟩

run_cmd do
  checkNativeProofAxioms ``Vector.after

end NativeProof.LocalCCleanup
