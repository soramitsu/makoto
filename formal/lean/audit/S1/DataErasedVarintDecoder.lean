import DataErasedVarintTransfer

/-! The two result tags are unchanged by moving the returned value from
    the callee, and an unreachable unwrap cannot supply a byte. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Decode
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8192
attribute [local instance] wire

def transfer (v : Nat → Term) (one two : Term) : Rule :=
  let call := (returned v).imp ((Fold.unwrap (v 21) one).eq (read0 (v 0) (v 2) (plus (v 7) 1)))
  ⟨⟨call :: advanced v :: moved v,(Fold.tag (v 25) 0).imp (actual v (v 25) two 23),[]⟩,by
    intro p ρ _ facts
    obtain ⟨input,rest⟩ := List.forall_mem_cons.mp facts
    have moves := (List.forall_mem_cons.mp rest).2
    rw [Term.imp,Term.holdsImp]
    intro yes
    have h := (sameTag moves).mp yes
    have pos := atNext rest yes
    dsimp only [call] at input
    rw [Term.imp,Term.holdsImp] at input
    have val := input h
    rw [Term.holdsEq,Fold.unwrap,Term.valIte,if_pos h] at val
    rw [actual,Term.holdsEq,Fold.unwrap,Term.valIte,if_pos yes,valRead,pos]
    rw [valRead] at val
    simp [moved] at moves
    rw [payload,Term.valPayload,moves.2.2,moves.2.1]
    exact val⟩

def rules (g : Obligation) : List Rule :=
  let v := localSlot g
  let a := (fallback g.claim).getD .nil
  let b := (g.hyps.findSome? fallback).getD .nil
  [Fold.impossible (v 4) Fold.emptyRead] ++ controls v ++ early v ++
    errors v (v 10) (v 9) a ++ errors v (v 12) (v 11) a ++ errors v (v 22) (v 21) a ++
    resultRules v ++ [transfer v b a]

#print axioms transfer
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Decode
