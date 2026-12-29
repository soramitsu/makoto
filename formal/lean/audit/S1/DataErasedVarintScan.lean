import DataErasedVarintGuard

/-! Preservation, strict decrease and all scan exit cases. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Scan
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 8192
attribute [local instance] wire

def init (v : Nat → Term) := fits (v 0) (v 2) (v 1)
def measure (v : Nat → Term) (j : Nat) := invariant (v 2) (v j) (v 1)
def offset (v : Nat → Term) := (v 3).eq (v 2)
def atIndex (v : Nat → Term) (j : Nat) := stopTerm (v 0) (v j) (v 1) (plus (v 2) 10)
def aligned (v : Nat → Term) (j : Nat) := (atIndex v 2).eq (atIndex v j)
def base (v : Nat → Term) := [init v,Little.word (v 2),measure v 4]
def moved (v : Nat → Term) :=
  [(v 17).eq (v 4),(v 18).eq (plus (v 17) 1),(v 19).eq (v 18)]

def before (v : Nat → Term) : List Rule :=
  let pos := ((v 3).lt (v 1)).and ((sub (v 3) (v 2)).lt (.int 10))
  [⟨⟨[init v,Little.word (v 3),pos],(v 3).inside (v 0),[]⟩,by
    intro p ρ _ facts
    simp [init,fits,Little.word,Little.unsigned,pos] at facts
    simp [Term.inside]; omega⟩,
   ⟨⟨[offset v,init v],measure v 3,[]⟩,by
     intro p ρ _ facts
     simp [offset,init,fits] at facts
     simp [measure,invariant,sub,numeric,facts.1,facts.2.1]⟩,
   ⟨⟨[offset v],aligned v 3,[]⟩,by
     intro p ρ _ facts
     simp [offset] at facts
     simp [aligned,atIndex,stopTermVal,facts]⟩,
   ⟨⟨[measure v 4],Little.word (sub (v 4) (v 2)),[]⟩,by
     intro p ρ _ facts
     simp [measure,invariant,sub,numeric] at facts
     simp [Little.word,Little.unsigned,sub,numeric]; omega⟩,
   ⟨⟨init v :: yes (v 10) :: guard v,(v 4).lt (.len (v 0)),[]⟩,by
     intro p ρ _ facts
     simp only [List.forall_mem_cons] at facts
     obtain ⟨pre,t,h⟩ := facts
     have pass := (initial h).1.mp t
     dsimp only at pass
     simp [init,fits] at pre
     simp; omega⟩,
   ⟨⟨[measure v 4],measure v 4,[]⟩,by
     intro p ρ _ facts; exact facts _ (.head _)⟩]

def preserve (v : Nat → Term) : List Rule :=
  let common := base v ++ (moved v ++ testFacts v)
  let change := sub (v 1) (v 4)
  let decrease := ((Term.int 0).le change).and ((sub (v 1) (v 19)).lt change)
  [⟨⟨Little.word (v 1) :: (v 17).eq (v 4) :: (base v ++ testFacts v),
      Little.word (plus (v 17) 1),[]⟩,by
    intro p ρ _ facts
    simp only [List.forall_mem_cons,List.forall_mem_append] at facts
    obtain ⟨bound,e,prev,t⟩ := facts
    have hit := taking t
    dsimp only at hit
    simp [base,Little.word,Little.unsigned,measure,invariant] at prev bound
    simp [Little.word,Little.unsigned,plus,Little.add,numeric,show ((v 17).val p ρ) = (v 4).val p ρ from e]
    omega⟩,
   ⟨⟨common,measure v 19,[]⟩,by
     intro p ρ _ facts
     simp only [common,List.forall_mem_append] at facts
     obtain ⟨prev,step,t⟩ := facts
     have hit := taking t
     simp [base,measure,invariant,moved,plus,Little.add,numeric] at prev step
     simp [measure,invariant,sub,numeric]
     grind only [Image.numInt]⟩,
   ⟨⟨aligned v 4 :: common,aligned v 19,[]⟩,by
     intro p ρ _ facts
     simp only [common,List.forall_mem_cons,List.forall_mem_append] at facts
     obtain ⟨inv,prev,step,t⟩ := facts
     obtain ⟨⟨small,limit⟩,high⟩ := taking t
     dsimp only at small limit high
     simp [base,init,fits,Little.word,Little.unsigned,measure,invariant] at prev
     simp [moved,plus,Little.add,numeric] at step
     obtain ⟨x,y,z⟩ := step
     simp only [aligned,atIndex,Term.holdsEq,stopTermVal,plus,Little.add,Term.valBin,
       Term.valInt,numeric,Image.numInt] at inv ⊢
     rw [inv,z,y,x,stop,if_neg (by omega),if_neg (by omega),if_neg (by omega)]⟩,
   ⟨⟨common,decrease,[]⟩,by
     intro p ρ _ facts
     simp only [common,List.forall_mem_append] at facts
     obtain ⟨prev,step,t⟩ := facts
     have hit := taking t
     simp [moved,plus,Little.add,numeric] at step
     simp [decrease,change,sub,numeric]
     grind only [Image.numInt]⟩]

#print axioms before
#print axioms preserve
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Scan
