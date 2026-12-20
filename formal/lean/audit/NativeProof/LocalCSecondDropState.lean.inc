import LocalCSecondRelease
import LocalCSecondSetup
import LocalCCleanupPair

/-!
The input range, allocation serial and drop index may all differ.
Compaction always takes the final live block, including its original
bytes and claimed field. Derive readability from the named fields.
-/
namespace NativeProof.LocalCSecond
open LocalCFrame (Visible Memory Byte Cell window)
open LocalCPrepare (Static Same block used count)
open LocalCMove (Readable)
open LocalCReuse (Plan Registered)
open LocalCTest (word)
structure State (v : Visible) (m : Memory) (base total i : Nat) : Prop where
  s : Static v m
  bound : total ≤ 2
  index : i ≤ total
  row : word v m 6960 8 = some 2
  active : word v m 880 4 = some 1
  live : word v m 864 8 = some (total-i)
  serial : word v m 872 8 = some (base+total)
  drops : word v m 6984 8 = some i
  tick : word v m 888 8 = some (total+i)
  slots : ∀ j, j < total-i → Readable m (block j) 36

structure Slot (v : Visible) (m : Memory) (j i ptrAddr n : Nat) : Prop where
  ptr : word v m (block j) 8 = some ptrAddr
  size : word v m (block j+8) 8 = some n
  id : word v m (block j+16) 8 = some (i+1)
  range : 8192 ≤ ptrAddr ∧ ptrAddr+n ≤ 8208
  bytes : Readable m ptrAddr n

structure Vector (v : Visible) (m : Memory) (a i : Nat) (bs : List Byte) : Prop where
  live : Readable m a 24
  ptr : word v m a 8 = some i
  cap : word v m (a+16) 8 = some bs.length
  bound : bs.length ≤ 8

structure Start (v : Visible) (m : Memory) (base a b : Nat) (key val : List Byte) : Prop where
  plan : Plan a b key val
  state : State v m base (count key val) 0
  pairLive : Readable m 4096 48
  left : Vector v m 4096 a key
  right : Vector v m 4120 b val
  first : key ≠ [] → Slot v m 0 base a key.length
  second : val ≠ [] → Slot v m (used 0 key) (base+used 0 key) b val.length


variable {v : Visible} {m u : Memory} {key val bs : List Byte} {base a b i : Nat}

theorem Vector.after (vec : Vector v m a i bs) (same : Same m u a 24) :
    Vector v u a i bs := by
  have left : Same m u a 8 := fun j hj => same j (by omega)
  have right : Same m u (a+16) 8 := by
    intro j hj
    rw [Nat.add_assoc]
    exact same _ (by omega)
  exact ⟨same.live vec.live,left.wordAt vec.ptr,right.wordAt vec.cap,vec.bound⟩


theorem blocks (r : Registered v m base a b key val) (hi : i < count key val) :
    Readable m (block i) 36 := by
  obtain ⟨ptr,xs,src,_,covered⟩ := r.ids.coverage i hi
  have h := covered.active
  have reg := h.registered
  have bytes : Readable m (block i+24) xs.length := by
    have w : LocalCInput.Write m m (block i+24) xs := ⟨h.original,fun _ _ => rfl⟩
    exact w.live
  intro j hj
  by_cases p : j < 8
  · exact (LocalCBucketEnd.initializedWord reg.pointer).1 _ p
  by_cases n : j < 16
  · rw [show block i+j = block i+8+(j-8) by omega]
    exact (LocalCBucketEnd.initializedWord reg.size).1 _ (by omega)
  by_cases id : j < 24
  · rw [show block i+j = block i+16+(j-16) by omega]
    exact (LocalCBucketEnd.initializedWord reg.identity).1 _ (by omega)
  rw [show block i+j = block i+24+(j-24) by omega]
  by_cases orig : j-24 < xs.length
  · exact bytes _ orig
  exact ⟨0,h.rest _ (by omega) (by omega)⟩

run_cmd do
  checkNativeProofAxioms ``Vector.after
  checkNativeProofAxioms ``blocks

end NativeProof.LocalCSecond
