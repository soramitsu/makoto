import LocalCPrepareRead

/-!
On a new row the live slot and event index both start at zero.
The allocation serial continues across rows. A successful allocator
choice determines the address independently of all three counters.
-/
namespace NativeProof.LocalCRegrant
open LocalCFrame (Visible Memory Cell window)
open LocalCPrepare (Static block event fields image Untouched)
open LocalCMove (Writable)
open LocalCTest (word)

structure Counts (v : Visible) (m : Memory) (i s : Nat) : Prop where
  stat : Static v m
  live : word v m 864 8 = some i
  serial : word v m 872 8 = some s
  tick : word v m 888 8 = some i

structure Registered (v : Visible) (m : Memory) (i s ptr n : Nat) : Prop where
  pointer : word v m (block i) 8 = some ptr
  size : word v m (block i+8) 8 = some n
  identity : word v m (block i+16) 8 = some (s+1)

structure Captured (m : Memory) (i s ptr n : Nat) : Prop where
  tag : m (event i) = .byte 65
  data : window m ⟨event i+8,24⟩ = (fields (s+1) ptr n).map Cell.byte

def Far (i ptr n j : Nat) := Untouched i j ∧ (j < ptr ∨ ptr+n ≤ j)

structure Allocated (v : Visible) (m u : Memory) (i s ptr n : Nat) : Prop where
  counts : Counts v u (i+1) (s+1)
  registered : Registered v u i s ptr n
  header : window u ⟨block i,36⟩ = (image ptr n (s+1)).map Cell.byte
  entry : Captured u i s ptr n
  grant : Writable u ptr n
  frame : ∀ j, Far i ptr n j → u j = m j

end NativeProof.LocalCRegrant
