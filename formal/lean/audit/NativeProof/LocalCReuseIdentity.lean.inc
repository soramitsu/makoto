import LocalCReuseSlots
import LocalCCleanupStep

/-!
The new live IDs form exactly the interval above the serial left by
the first row. Relate a new grant at a retired address to the former
release. The two lengths may differ. Only the intersection was both
freed in the old map and made readable by this grant.
-/
namespace NativeProof.LocalCReuse
open LocalCFrame (Visible Memory Byte)
open LocalCPrepare (used count block heap)
open LocalCRegrant (Counts)
open LocalCCleanup (Gone)
open LocalCTest (word)

structure Identities (v : Visible) (m : Memory) (base a b : Nat) (key val : List Byte) : Prop where
  counts : Counts v m (count key val) (base + count key val)
  coverage : ∀ i, i < count key val → ∃ ptr xs src,
    Occupant a b key val i ptr xs src ∧ Covered v m base i ptr xs src
  exactSlot : ∀ i ptr n id, LiveSlot v m i ptr n id ↔
    (∃ xs src, Occupant a b key val i ptr xs src ∧ xs.length = n) ∧ id = base+i+1
  interval : ∀ id, (∃ i ptr n, LiveSlot v m i ptr n id) ↔
    base < id ∧ id ≤ base + count key val
  stale : ∀ i, i < count key val → ∀ old, old ≤ base →
    word v m (block i+16) 8 ≠ some old
  apart : ∀ i j ptr q n k id other,
    LiveSlot v m i ptr n id → LiveSlot v m j q k other → i ≠ j →
    id ≠ other ∧ ptr ≠ q ∧ (ptr+n ≤ q ∨ q+k ≤ ptr)
  reused : ∀ old j priorSize i n id, j < base → Gone old base j priorSize →
    LiveSlot v m i (heap j) n id →
    j+1 < id ∧ ∀ k, k < priorSize → k < n →
      old (heap j+k) = .freed ∧ ∃ byte, m (heap j+k) = .byte byte

variable {v : Visible} {m : Memory} {base a b i j ptr q src dst : Nat}
  {key val xs ys : List Byte}

theorem separateSlots (plan : Plan a b key val)
    (first : Occupant a b key val i ptr xs src)
    (second : Occupant a b key val j q ys dst) (ne : i ≠ j) :
    ptr ≠ q ∧ (ptr+xs.length ≤ q ∨ q+ys.length ≤ ptr) := by
  have disjoint := plan.apart
  rcases first with ⟨lk,ii,pp,xx,_⟩ | ⟨lk,ii,pp,xx,_⟩ <;>
    rcases second with ⟨rv,jj,qq,yy,_⟩ | ⟨rv,jj,qq,yy,_⟩
  all_goals
    rw [pp,qq,xx,yy]
    have l := List.length_pos_iff.mpr lk
    have r := List.length_pos_iff.mpr rv
    omega

theorem identities (left : Object v m 0 base a 6992 24 key)
    (right : Object v m (used 0 key) (used base key) b 7000 7008 val)
    (plan : Plan a b key val)
    (counts : Counts v m (count key val) (base + count key val)) :
    Identities v m base a b key val := by
  have full (i : Nat) (lt : i < count key val) :
      ∃ ptr xs src, Occupant a b key val i ptr xs src ∧ Covered v m base i ptr xs src := by
    obtain ⟨addr,bs,id,owner⟩ := occupantAt (a := a) (b := b) lt
    exact ⟨addr,bs,id,owner,coverInput left right counts owner⟩
  refine ⟨counts,full,fun _ _ _ _ => classify left right counts,?_,?_,?_,?_⟩
  · intro id
    constructor
    · rintro ⟨i,addr,n,slot⟩
      have lt := slot.bound counts.live
      have eq := ((classify left right counts).mp slot).2
      omega
    · rintro ⟨lo,hi⟩
      let i := id-(base+1)
      have lt : i < count key val := by unfold i; omega
      obtain ⟨addr,bs,_,_,cover⟩ := full i lt
      have eq : id = base+i+1 := by unfold i; omega
      rw [eq]
      exact ⟨i,addr,bs.length,cover.slot⟩
  · intro i lt old prior got
    obtain ⟨_,_,_,_,cover⟩ := full i lt
    have eq := Option.some.inj (cover.slot.identity.symm.trans got)
    omega
  · intro i j addr q n k id other one two ne
    obtain ⟨⟨_,_,first,rfl⟩,x⟩ := (classify left right counts).mp one
    obtain ⟨⟨_,_,second,rfl⟩,y⟩ := (classify left right counts).mp two
    exact ⟨by omega,separateSlots plan first second ne⟩
  · intro old j priorSize i n id prior gone current
    obtain ⟨⟨_,_,owner,rfl⟩,eq⟩ := (classify left right counts).mp current
    have now := coverInput left right counts owner
    exact ⟨by omega,fun k hk hn => ⟨gone.2 k hk,now.readable k hn⟩⟩

run_cmd do
  checkNativeProofAxioms ``separateSlots
  checkNativeProofAxioms ``identities

end NativeProof.LocalCReuse
