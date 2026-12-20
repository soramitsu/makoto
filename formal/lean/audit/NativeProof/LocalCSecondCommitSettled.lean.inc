import LocalCSecondGrantPush
import LocalCSecondCommit

/-!
Reconcile the child bucket and owner after resetting inside and
committing to the selected owner. Keep the payload and registry
images even when either address has appeared in the previous row.
-/
namespace NativeProof.LocalCSecondGrant
open LocalCFrame (Visible Memory Byte Cell window)
open LocalCAppend (Returned parent target targetBound)
open LocalCPrepare (Same count used block event image)
open LocalCEntry (Words chain)
open LocalCRegrant (Counts Registered Captured)
open LocalCReuse (Object idOf)
open LocalCTest (word)
open LocalCHash (bucket)
open LocalCTableInit (Zero)

structure Settled (v : Visible) (z : Memory) (base a b : Nat) (key val bs : List Byte) : Prop where
  left : Object v z 0 base a 6992 24 key
  right : Object v z (used 0 key) (used base key) b 7000 7008 val
  words : Words v z (target key) 8208 1
  bytes : window z ⟨8208,bs.length⟩ = bs.map Cell.byte
  counts : Counts v z (count key val+1) (base+count key val+1)
  registered : Registered v z (count key val) (base+count key val) 8208 48
  recorded : Captured z (count key val) (base+count key val) 8208 48
  header : window z ⟨block (count key val),36⟩ =
    (image 8208 48 (base+count key val+1)).map Cell.byte
  id : word v z 7040 8 = some (base+count key val+1)
  request : word v z 7032 8 = some 48
  outside : word v z 880 4 = some 0
  keyID : word v z (parent key+24) 8 = some (idOf base key)
  valID : word v z (parent key+32) 8 = some (idOf (used base key) val)
  ownerWords : Words v z (parent key) (base+count key val+1) 1
  ownerBytes : window z ⟨parent key+24,16⟩ = (ids base key val).map Cell.byte
  other : ∀ i, i < 4 → i ≠ (bucket key).val → Zero z (chain i) 24

variable {v : Visible} {m t w z : Memory} {base a b i s ptr id dst n : Nat}
  {key val bs xs : List Byte}

theorem unchanged (reset : Returned v t w) (owner : Committed v w z base s key val)
    (range : a+n ≤ 256 ∨ (864 ≤ a ∧ a+n ≤ 880) ∨ 884 ≤ a) : Same t z a n := by
  have localOwner := owner.keep (a := a) (n := n) (by omega)
  exact fun j hj => (localOwner _ hj).trans (reset.same _ (by omega))

theorem preserved (reset : Returned v t w) (owner : Committed v w z base s key val)
    (whereID : 884 ≤ id) (whereArg : dst = 24 ∨ dst = 7008)
    (obj : Object v t i n ptr id dst xs) : Object v z i n ptr id dst xs := by
  apply obj.keep (unchanged reset owner (by omega)) (unchanged reset owner (by omega))
  · by_cases nil : xs = []
    · subst xs
      exact fun _ h => by cases h
    have range := obj.place.range nil
    exact unchanged reset owner (by omega)
  · exact fun _ => ⟨unchanged reset owner (by unfold block;omega),
      unchanged reset owner (by unfold event;omega)⟩

theorem settled (push : Pushed v m t (count key val) (base+count key val) (target key) bs)
    (left : Object v m 0 base a 6992 24 key)
    (right : Object v m (used 0 key) (used base key) b 7000 7008 val)
    (reset : Returned v t w) (owner : Committed v w z base (base+count key val) key val) :
    Settled v z base a b key val bs := by
  have bound := targetBound key
  have keep {addr k : Nat} (ok : addr+k ≤ 256 ∨ (864 ≤ addr ∧ addr+k ≤ 880) ∨ 884 ≤ addr) :
      Same t z addr k := unchanged reset owner ok
  have blk : Same t z (block (count key val)) 36 := keep (by unfold block;omega)
  exact ⟨preserved reset owner (by decide) (by decide) (push.left bound left),
    preserved reset owner (by decide) (by decide) (push.right bound right),
    push.words.after (keep (by omega)),(LocalCHash.Same.image (keep (by omega))).trans push.bytes,
    ⟨push.counts.stat.after (reset.mapped.trans owner.map),(keep (by decide)).wordAt push.counts.live,
     (keep (by decide)).wordAt push.counts.serial,(keep (by decide)).wordAt push.counts.tick⟩,
    keepBlock push.registered blk,keepEvent push.recorded (keep (by unfold event;omega)),
    (LocalCHash.Same.image blk).trans push.header,(keep (by decide)).wordAt push.id,
    (keep (by decide)).wordAt push.request,(owner.keep (by decide)).wordAt reset.outside,
    owner.keyID,owner.valID,owner.words,owner.bytes,owner.other⟩

run_cmd do
  checkNativeProofAxioms ``unchanged
  checkNativeProofAxioms ``preserved
  checkNativeProofAxioms ``settled

end NativeProof.LocalCSecondGrant
