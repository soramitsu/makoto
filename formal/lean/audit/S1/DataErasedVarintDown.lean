import DataErasedVarintFold

/-! Arithmetic and domain checks for folding the digits in reverse. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint.Fold
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 8192
attribute [local instance] wire

def impossible (r t : Term) : Rule :=
  ⟨⟨[success r,(Term.tag 3 r).eq (.int 1)],t,[]⟩,by
    intro p ρ _ facts
    simp [success] at facts
    omega⟩

def init (v : Nat → Term) : List Rule :=
  let top := (v 5).eq (endAt v)
  [⟨⟨[start v,domain (v 0),Little.word (v 2)],Little.word (endAt v),[]⟩,by
    intro p ρ _ facts
    simp [start,domain,Little.word,Little.unsigned] at facts
    simp [Little.word,Little.unsigned,endAt,plus,Little.add,numeric]
    omega⟩,
   ⟨⟨[start v,saved v,top],interval v 5,[]⟩,by
     intro p ρ _ facts
     simp [start,saved,top] at facts
     simp [interval,facts.2.1,facts.2.2,endAt,plus,Little.add,numeric] <;> grind only [Image.numInt]⟩,
   ⟨⟨[(v 4).eq (.int 0),top],(v 4).eq (sum v 5),[]⟩,by
     intro p ρ _ facts
     simp only [top,List.forall_mem_cons,Term.holdsEq,Term.valInt] at facts
     rw [Term.holdsEq,sum,valRead,facts.1,facts.2.1,eval,if_pos (Int.le_refl _)]⟩,
   ⟨⟨[saved v],pos v,[]⟩,by
     intro p ρ _ facts; exact Eq.symm (facts _ (.head _))⟩,
   ⟨⟨[pos v],pos v,[]⟩,by
     intro p ρ _ facts; exact facts _ (.head _)⟩]

structure Bounds (n s i j k e : Int) : Prop where
  lo : 0 ≤ s
  before : s ≤ i
  next : i + 1 = j
  saved : k = j
  limit : j ≤ 18446744073709551615
  high : j ≤ e
  enough : e ≤ n

variable {p : Program} {ρ : Valuation} {v : Nat → Term}

theorem decrease (facts : ∀ t ∈ changed v, t.holds p ρ) :
    Bounds ((v 0).val p ρ).children.length ((v 3).val p ρ).num
      ((v 11).val p ρ).num ((v 7).val p ρ).num ((v 9).val p ρ).num ((endAt v).val p ρ).num := by
  simp [changed,down,interval,start,pos,bump,Scan.test,Scan.yes,Term.yes,Little.word,
    Little.unsigned,last,endAt,plus,Little.add,numeric] at facts
  obtain ⟨_,_,_,_,_,_,_,test,hit,_⟩ := facts
  have rises := Scan.decision.mp (test.symm.trans hit)
  simp only [endAt,plus,Little.add,Term.valBin,Term.valInt,Image.numInt,numeric]
  constructor <;> grind only [Image.numInt]

macro "decreased" : tactic =>
  `(tactic| (
    intro p ρ _ facts
    obtain ⟨pos,low,succ,same,top,limit,size⟩ := decrease facts
    simp only [interval,Term.holdsAnd,Term.holdsLe,Term.holdsLt,Term.valInt,Term.valLen,
      Image.numInt,Term.inside,prefixBounds]
    omega))

def bounds (v : Nat → Term) : List Rule :=
  [⟨⟨changed v,interval v 11,[]⟩,by decreased⟩,
   ⟨⟨changed v,((Term.int 0).le (v 7)).and ((v 11).lt (v 7)),[]⟩,by decreased⟩,
   ⟨⟨changed v,(v 11).lt (.len (v 0)),[]⟩,by decreased⟩,
   ⟨⟨changed v,(v 11).inside (v 0),[]⟩,by decreased⟩,
   ⟨⟨changed v,prefixBounds v,[]⟩,by decreased⟩,
   ⟨⟨down v,Little.word (last (v 9)),[]⟩,by
     intro p ρ _ facts
     simp [down,bump,Scan.test,Scan.yes,Term.yes,Little.word,Little.unsigned] at facts
     obtain ⟨_,_,_,_,_,test,hit,_⟩ := facts
     have rises := Scan.decision.mp (test.symm.trans hit)
     simp [Little.word,Little.unsigned,last,numeric]
     grind only⟩]

def monotone (g : Obligation) : Rule :=
  let v := localSlot g
  ⟨⟨domain (v 0) :: changed v,order v,[]⟩,by
    intro p ρ _ facts
    obtain ⟨array,prev⟩ := List.forall_mem_cons.mp facts
    obtain ⟨pos,low,succ,_,_,limit,size⟩ := decrease prev
    simp only [order,sum,Term.holdsGe,valRead,Image.numInt]
    exact mono (positive array) pos low (by omega) size⟩

#print axioms impossible
#print axioms decrease
#print axioms monotone
end Makoto.S1.Raw.Full.Goal.Erased.Varint.Fold
