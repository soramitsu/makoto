import DataErasedVarintOutside

/-! Empty intervals establish the initial invariants. Bounds for every
    later quantified access follow from room and preservation of size. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Put
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192
attribute [local instance] wire

def init (g : Obligation) : List Rule :=
  let v := localSlot g
  let old := (v 3).eq (v 1)
  let first := (v 4).eq (v 2)
  [⟨⟨[old,first],total v 3 4,[]⟩,by
    intro p ρ _ facts
    simp [old,first] at facts
    simp [total,limit,valSize,Little.add,facts.1,facts.2]⟩,
   ⟨⟨[old],notZero v 3 4,[]⟩,by
     intro p ρ _ facts
     simp [old] at facts; simp [notZero,facts]⟩,
   ⟨⟨[],sameSize v 0,[]⟩,by intro p ρ _ _;simp [sameSize]⟩,
   ⟨⟨[old,first],(hornerTerm (v 0) (v 1) (v 3) (v 4)).eq (v 2),[]⟩,by
     intro p ρ _ facts
     simp [old,first] at facts
     rw [Term.holdsEq,sumTermVal,facts.1,facts.2,horner,if_pos (.inl (Int.le_refl _))]⟩,
   ⟨⟨[old,inside v 3 (v 5)],(v 5).inside (v 0),[]⟩,by
     intro p ρ _ facts
     simp [old,inside] at facts
     exfalso;grind only⟩,
   ⟨⟨[old],continuation v 0 3,[]⟩,by
     intro p ρ _ facts
     simp [old] at facts
     rw [continuationIff,facts]
     intro i lo hi;exact (Int.not_lt_of_ge lo hi).elim⟩,
   ⟨⟨[],outside v 0 3,[]⟩,by
     intro p ρ _ _
     rw [outsideIff]
     exact fun _ _ _ _ => rfl⟩,
   ⟨⟨[(v 5).inside (v 0)],(v 5).inside (v 0),[]⟩,by intro p ρ _ facts;exact facts _ (.head _)⟩]

def indexChecks (v : Nat → Term) (n j k x : Nat) : List Rule :=
  let size := sameSize v n
  let current := (v j).inside (v n)
  let needs := [Little.word (v 1),space v,total v k x,size,inside v k (v j)]
  [⟨⟨needs,current,[]⟩,by
    intro p ρ _ facts
    have pos := bound ((v x).val p ρ).num
    simp [needs,total,size,sameSize,inside,Little.word,Little.unsigned,space,limit,Little.add,numeric,
      valSize] at facts
    simp [current,Term.inside];omega⟩,
   ⟨⟨[current],current,[]⟩,by intro p ρ _ facts;exact facts _ (.head _)⟩,
   ⟨⟨[size,current],(v j).inside (v 0),[]⟩,by
     intro p ρ _ facts
     simp [size,sameSize,current,Term.inside] at facts
     simp [Term.inside];omega⟩]

def assembled (v : Nat → Term) := (carriedBy v 5).eq (v 2)

def results (v : Nat → Term) : List Rule :=
  let tail := quotient (v 7)
  let invariant := [(v 9).eq (v 5),assembled v]
  [⟨⟨[framed v 14,equal v 14 tail] ++ invariant ++ count v ++ after v,
      (hornerTerm (v 14) (v 1) (v 19) (v 16)).eq (v 2),[]⟩,by
     intro p ρ _ facts
     simp only [invariant,assembled,framed,equal,extended,carriedBy,count,after,
       List.forall_mem_append,List.forall_mem_cons,Term.holdsEq,sumTermVal,
       plus,Little.add,Term.valBin,Term.valInt,numeric,Image.numInt] at facts
     rw [Term.holdsEq,sumTermVal]
     grind only⟩,
   ⟨⟨[framed v 12,equal v 12 (.int 0),endAt v] ++ invariant,
       (read0 (v 12) (v 1) (v 13)).eq (v 2),[]⟩,by
     intro p ρ _ facts
     simp only [invariant,assembled,framed,equal,extended,carriedBy,endAt,
       List.forall_mem_append,List.forall_mem_cons,Term.holdsEq,sumTermVal,
       plus,Little.add,Term.valBin,Term.valInt,numeric,Image.numInt] at facts
     rw [Term.holdsEq,read0,sumTermVal,Term.valInt]
     grind only⟩]

#print axioms init
#print axioms indexChecks
#print axioms results
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Put
