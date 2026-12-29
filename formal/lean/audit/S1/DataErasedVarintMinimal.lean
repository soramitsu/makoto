import DataErasedVarintAssemble

/-! The exit writes the low digit without its continuation bit. The
    accumulator can reach zero only when no earlier digit was emitted. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Put
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192
attribute [local instance] wire

def shapeRule (g : Obligation) : Rule :=
  let v := localSlot g
  ⟨⟨continuation v 5 6 :: endAt v :: endByte v,shape (v 12) (v 1) (v 13),[]⟩,by
    intro p ρ _ facts
    simp only [List.forall_mem_cons] at facts
    obtain ⟨prev,top,rest⟩ := facts
    have byte := lastDigit rest
    simp only [endByte,List.forall_mem_cons,List.forall_mem_append] at rest
    have put := write rest.2.2
    have old : (v 9).val p ρ = (v 5).val p ρ := rest.2.2 _ (.head _)
    rw [continuationIff] at prev
    simp [endAt,plus,Little.add,numeric] at top
    rw [holdsShape,top,Image.numInt]
    have lo := put.before
    have hi := put.room
    refine ⟨⟨⟨⟨put.start,by omega⟩,by omega⟩,?_⟩,?_⟩
    · intro j h
      have left := put.start
      rw [← put.rest j (by omega) (by omega),old]
      exact prev j h.1 (show j < ((v 6).val p ρ).num by omega)
    · simpa [byte.1] using byte.2⟩

def minimalRule (v : Nat → Term) : Rule :=
  ⟨⟨notZero v 6 7 :: endAt v :: endByte v,minimal (v 12) (v 1) (v 13),[]⟩,by
    intro p ρ _ facts
    simp only [List.forall_mem_cons] at facts
    obtain ⟨small,top,rest⟩ := facts
    have byte := lastDigit rest
    simp only [endByte,List.forall_mem_cons,List.forall_mem_append] at rest
    have put := write rest.2.2
    simp [endAt,plus,Little.add,numeric] at top
    rw [holdsMinimal,Minimal,top,Image.numInt]
    simp [notZero] at small
    rcases small with first|nonzero
    · left;rw [first];omega
    · right
      have pos := Int.le_trans put.start put.before
      have hi := put.room
      rw [atByte,if_pos (by omega),Int.add_sub_cancel,byte.1]
      intro zero
      rw [zero,Image.numInt] at nonzero
      omega⟩

def rules (g : Obligation) : List Rule :=
  let v := localSlot g
  init g ++ arithmetic v ++ growth v ++ digits v ++ clauses g 12 13 14 ++ clauses g 10 11 12 ++
    laws v ++ quantified g ++ indexChecks v 5 8 6 7 ++ indexChecks v 14 20 19 16 ++
    results v ++ [shapeRule g,minimalRule v]

#print axioms shapeRule
#print axioms minimalRule
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Put
