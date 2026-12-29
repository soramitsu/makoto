import DataErasedVarintScan

/-! Distinguish a terminating byte from end of input and exhaustion of
    the ten-byte bound. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Scan
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 8192
attribute [local instance] wire

def rest (v : Nat → Term) := aligned v 4 :: base v

def finish (v : Nat → Term) : List Rule :=
  let absent := (atIndex v 2).eq (.int (-1))
  let found := (atIndex v 2).eq (v 4)
  let last := (Little.get (v 0) (v 4)).lt (.int 128)
  [⟨⟨exitFacts v,(bounded v).imp last,[]⟩,by
    intro p ρ _ facts
    rw [Term.imp,Term.holdsImp]
    exact fun ok => exiting facts ok⟩,
   ⟨⟨rest v ++ exitFacts v,(bounded v).imp found,[]⟩,by
     intro p ρ _ facts
     obtain ⟨frame,out⟩ := List.forall_mem_append.mp facts
     rw [Term.imp,Term.holdsImp]
     intro valid
     have done := exiting out valid
     simp [bounded,sub,numeric] at valid
     simp only [rest,List.forall_mem_cons] at frame
     obtain ⟨same,prev⟩ := frame
     simp [base,init,fits,Little.word,Little.unsigned,measure,invariant] at prev
     simp only [aligned,atIndex,found,Term.holdsEq,stopTermVal,plus,Little.add,Term.valBin,
       Term.valInt,numeric,Image.numInt] at same ⊢
     rw [same,stop,if_neg (by omega),if_neg (by omega),if_pos done]⟩,
   ⟨⟨[aligned v 4],((v 4).eq (v 1)).imp absent,[]⟩,by
     intro p ρ _ facts
     simp only [List.forall_mem_cons,aligned,atIndex,Term.holdsEq,stopTermVal] at facts
     have facts := facts.1
     dsimp only [absent]
     rw [Term.imp,Term.holdsImp,Term.holdsEq,Term.holdsEq,atIndex,stopTermVal]
     intro eq
     rw [facts,eq,stop,if_pos (Int.le_refl _)]
     rfl⟩,
   ⟨⟨[aligned v 4],((sub (v 4) (v 2)).eq (.int 10)).imp absent,[]⟩,by
     intro p ρ _ facts
     simp [aligned,atIndex,stopTermVal,plus,Little.add,numeric] at facts
     simp [sub,Term.imp,absent,atIndex,stopTermVal,plus,Little.add,numeric]
     intro eq
     rw [facts,stop]
     split
     · rfl
     · rw [if_pos (by omega)]⟩]

def rules (v : Nat → Term) := before v ++ preserve v ++ finish v

#print axioms finish
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Scan
