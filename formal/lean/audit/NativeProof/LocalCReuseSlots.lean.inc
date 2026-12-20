import LocalCReuseObject

/-!
Classify the live prefix, independent of the data in retired slots.
An empty argument occupies no slot. A nonempty value can therefore be
in slot zero or one. Each slot's actual pointer, size and ID agree with
the caller's input, incoming ID and the allocation journal.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Memory Visible Byte)
open LocalCPrepare (used count block)
open LocalCRegrant (Counts)
open LocalCMove (Readable)
open LocalCTest (word)

def Occupant (a b : Nat) (key val : List Byte) (i ptr : Nat) (xs : List Byte) (src : Nat) :=
  (key ≠ [] ∧ i = 0 ∧ ptr = a ∧ xs = key ∧ src = 6992) ∨
  (val ≠ [] ∧ i = used 0 key ∧ ptr = b ∧ xs = val ∧ src = 7000)

structure LiveSlot (v : Visible) (m : Memory) (i ptr n id : Nat) : Prop where
  present : ∃ live, word v m 864 8 = some live ∧ i < live
  pointer : word v m (block i) 8 = some ptr
  size : word v m (block i+8) 8 = some n
  identity : word v m (block i+16) 8 = some id

structure Covered (v : Visible) (m : Memory) (base i ptr : Nat) (xs : List Byte) (src : Nat) : Prop where
  slot : LiveSlot v m i ptr xs.length (base+i+1)
  active : Active v m i (base+i) ptr xs
  incoming : word v m src 8 = some (base+i+1)
  readable : Readable m ptr xs.length

variable {v : Visible} {m : Memory} {a b base i ptr n id src : Nat} {key val xs : List Byte}

theorem occupantAt (lt : i < count key val) :
    ∃ ptr xs src, Occupant a b key val i ptr xs src := by
  by_cases first : i < used 0 key
  · have ne : key ≠ [] := by intro nil; simp [nil,used] at first
    rw [used,if_neg ne] at first
    exact ⟨a,key,6992,.inl ⟨ne,by omega,rfl,rfl,rfl⟩⟩
  · rw [count,used] at lt
    split at lt
    · exact (first lt).elim
    · exact ⟨b,val,7000,.inr ⟨by assumption,by omega,rfl,rfl,rfl⟩⟩

theorem coverInput (left : Object v m 0 base a 6992 24 key)
    (right : Object v m (used 0 key) (used base key) b 7000 7008 val)
    (counts : Counts v m (count key val) (base + count key val))
    (owner : Occupant a b key val i ptr xs src) : Covered v m base i ptr xs src := by
  rcases owner with ⟨ne,h1,h2,h3,h4⟩ | ⟨ne,h1,h2,h3,h4⟩
  all_goals subst i ptr xs src
  · have lt : 0 < count key val := by
      unfold count used
      rw [if_neg ne]
      split <;> decide
    have active := left.active ne
    have h := active.registered
    have incoming := left.identity
    rw [idOf,if_neg ne] at incoming
    exact ⟨⟨⟨_,counts.live,lt⟩,h.pointer,h.size,h.identity⟩,active,incoming,left.bytes⟩
  · have lt : used 0 key < count key val := by
      unfold count
      change used 0 key < if val = [] then used 0 key else used 0 key+1
      rw [if_neg ne]
      omega
    have index : used base key = base + used 0 key := by
      unfold used
      split <;> omega
    have active := right.active ne
    have incoming := right.identity
    rw [idOf,if_neg ne,index] at incoming
    rw [index] at active
    have h := active.registered
    exact ⟨⟨⟨_,counts.live,lt⟩,h.pointer,h.size,h.identity⟩,active,incoming,right.bytes⟩

theorem LiveSlot.bound (slot : LiveSlot v m i ptr n id)
    (live : word v m 864 8 = some (count key val)) : i < count key val := by
  obtain ⟨_,got,lt⟩ := slot.present
  rwa [← Option.some.inj (got.symm.trans live)]

theorem LiveSlot.unique {q k x : Nat} (slot : LiveSlot v m i ptr n id)
    (other : LiveSlot v m i q k x) : ptr = q ∧ n = k ∧ id = x :=
  ⟨Option.some.inj (slot.pointer.symm.trans other.pointer),
    Option.some.inj (slot.size.symm.trans other.size),
    Option.some.inj (slot.identity.symm.trans other.identity)⟩

theorem classify (left : Object v m 0 base a 6992 24 key)
    (right : Object v m (used 0 key) (used base key) b 7000 7008 val)
    (counts : Counts v m (count key val) (base + count key val)) :
    LiveSlot v m i ptr n id ↔
      (∃ xs src, Occupant a b key val i ptr xs src ∧ xs.length = n) ∧ id = base+i+1 := by
  constructor
  · intro slot
    obtain ⟨q,ys,atId,owner⟩ := occupantAt (a := a) (b := b) (slot.bound counts.live)
    obtain ⟨rfl,rfl,eq⟩ := slot.unique (coverInput left right counts owner).slot
    exact ⟨⟨ys,atId,owner,rfl⟩,eq⟩
  · rintro ⟨⟨ys,atId,owner,rfl⟩,rfl⟩
    exact (coverInput left right counts owner).slot

run_cmd do
  checkNativeProofAxioms ``occupantAt
  checkNativeProofAxioms ``coverInput
  checkNativeProofAxioms ``LiveSlot.bound
  checkNativeProofAxioms ``LiveSlot.unique
  checkNativeProofAxioms ``classify

end NativeProof.LocalCReuse
