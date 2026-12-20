import LocalCSecondCommitSettled
import LocalCReuseSlots

/-!
After inserting into a fresh bucket the active registry contains the
nonempty inputs in order, followed by exactly one storage block. Each
identity is the carried serial plus the one-based slot number.
-/
namespace NativeProof.LocalCSecondGrant
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (count used block)
open LocalCReuse (Occupant LiveSlot occupantAt)
open LocalCTest (word)

def Slot (a b : Nat) (key val : List Byte) (i ptr n : Nat) :=
  (∃ xs src, Occupant a b key val i ptr xs src ∧ xs.length = n) ∨
  (i = count key val ∧ ptr = 8208 ∧ n = 48)

variable {v : Visible} {z : Memory} {base a b i ptr n id src : Nat} {key val bs xs : List Byte}

theorem Settled.inputSlot (h : Settled v z base a b key val bs)
    (atSlot : Occupant a b key val i ptr xs src) :
    LiveSlot v z i ptr xs.length (base+i+1) ∧ ptr+xs.length ≤ 8208 ∧ 0 < xs.length := by
  rcases atSlot with ⟨ne,hi,hp,hx,_⟩ | ⟨ne,hi,hp,hx,_⟩
  all_goals subst i ptr xs
  · have r := (h.left.active ne).registered
    exact ⟨⟨⟨_,h.counts.live,by omega⟩,r.pointer,r.size,r.identity⟩,
      (h.left.place.range ne).2,List.length_pos_iff.mpr ne⟩
  · have r := (h.right.active ne).registered
    have lt : used 0 key < count key val := by
      change used 0 key < if val = [] then used 0 key else used 0 key+1
      rw [if_neg ne]
      omega
    have eq : used base key = base + used 0 key := by unfold used;split <;> omega
    rw [eq] at r
    exact ⟨⟨⟨_,h.counts.live,by omega⟩,r.pointer,r.size,r.identity⟩,
      (h.right.place.range ne).2,List.length_pos_iff.mpr ne⟩

theorem Settled.bucketSlot (h : Settled v z base a b key val bs) :
    LiveSlot v z (count key val) 8208 48 (base+count key val+1) :=
  ⟨⟨_,h.counts.live,by omega⟩,h.registered.pointer,h.registered.size,h.registered.identity⟩

theorem Settled.inventory (h : Settled v z base a b key val bs) :
    LiveSlot v z i ptr n id ↔ Slot a b key val i ptr n ∧ id = base+i+1 := by
  constructor
  · intro slot
    obtain ⟨_,live,lt⟩ := slot.present
    rw [Option.some.inj (live.symm.trans h.counts.live)] at lt
    by_cases eq : i = count key val
    · subst i
      obtain ⟨rfl,rfl,rfl⟩ := slot.unique h.bucketSlot
      exact ⟨.inr ⟨rfl,rfl,rfl⟩,rfl⟩
    obtain ⟨q,ys,src,atSlot⟩ := occupantAt (a := a) (b := b) (key := key) (val := val)
      (i := i) (by omega)
    obtain ⟨rfl,rfl,rfl⟩ := slot.unique (h.inputSlot atSlot).1
    exact ⟨.inl ⟨ys,src,atSlot,rfl⟩,rfl⟩
  · rintro ⟨whereSlot,rfl⟩
    rcases whereSlot with ⟨xs,src,atSlot,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact (h.inputSlot atSlot).1
    · exact h.bucketSlot

theorem Settled.interval (h : Settled v z base a b key val bs) :
    (∃ i ptr n, LiveSlot v z i ptr n id) ↔ base < id ∧ id ≤ base+count key val+1 := by
  constructor
  · rintro ⟨i,ptr,n,slot⟩
    have eq := (h.inventory.mp slot).2
    obtain ⟨_,live,lt⟩ := slot.present
    rw [Option.some.inj (live.symm.trans h.counts.live)] at lt
    omega
  · rintro ⟨lo,hi⟩
    by_cases top : id = base+count key val+1
    · rw [top]
      exact ⟨_,_,_,h.bucketSlot⟩
    let i := id-(base+1)
    have lt : i < count key val := by unfold i;omega
    obtain ⟨ptr,xs,src,atSlot⟩ := occupantAt (a := a) (b := b) lt
    rw [show id = base+i+1 by unfold i;omega]
    exact ⟨_,_,_,(h.inputSlot atSlot).1⟩

run_cmd do
  checkNativeProofAxioms ``Settled.inputSlot
  checkNativeProofAxioms ``Settled.bucketSlot
  checkNativeProofAxioms ``Settled.inventory
  checkNativeProofAxioms ``Settled.interval

end NativeProof.LocalCSecondGrant
