import SharedHeapAlias
import SharedValues

/-! Forgetting allocation identities at the value boundary. A shared
    Box<i64> clone has the same cursor and payload under the existing
    address-free duplicate rule. Both handles denote one physical entry. -/
namespace Makoto.S1.Raw.Full.SharedHeap
set_option autoImplicit false

def boxedImage (n : Int) : Makoto.S1.Value := .shared (.box (.num .i64 n))

theorem observedClone {s : State} {src dst j id : Nat} {xs : List Nat} {rs : List Entry}
    {v : Makoto.S1.Frame} {n : Int} {owner : Nat}
    (valid : Good s)
    (source : pick src s.cells =
      some (.active j xs ⟨id,boxed owner (number n .I64)⟩,rs))
    (available : free s dst = true)
    (old : v src = some (boxedImage n)) (vacantDst : v dst = none)
    (oracle : Heap.Oracle) :
    let live := .active dst (j::xs) ⟨id,boxed owner (number n .I64)⟩ :: rs
    let t := {s with cells := live}
    alias oracle s src dst = some t ∧ Good t ∧ t.books.Perm s.books ∧
      src ∈ j::xs ∧
      SharedCells.duplicate oracle s.data.next src dst v =
        some (t.data.next,setSlot v dst (some (boxedImage n))) ∧
      setSlot v dst (some (boxedImage n)) src = some (boxedImage n) := by
  obtain ⟨ran,post,books,_,hit,_⟩ := cloned valid source available oracle
  have diff : src ≠ dst := by rintro rfl; rw [old] at vacantDst; contradiction
  refine ⟨ran,post,books,hit,?_,(slot_frame _ _ diff).trans old⟩
  simp [SharedCells.duplicate,readSlot,old,vacantDst,diff,guard,boxedImage,Heap.run]
  rfl

end Makoto.S1.Raw.Full.SharedHeap
