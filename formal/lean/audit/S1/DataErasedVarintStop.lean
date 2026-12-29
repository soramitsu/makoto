import DataErasedVarintParts

/-! The three quantified premises and two applications of stop_of_shape.
    The quantified names cannot capture the outer goal's parameters. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint
open Schema Little Interleaved.Table.Shapes
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

attribute [local instance] wire
abbrev localSlot := Interleaved.Table.Shapes.slot

theorem fresh {g : Obligation} {i : Nat} {p : Program} {ρ : Valuation} {d : Image} :
    (localSlot g i).val p (ρ.with (.bound 1) d) = (localSlot g i).val p ρ := by
  unfold localSlot Interleaved.Table.Shapes.slot
  cases g.binders[i]? <;> rfl

def identical (v : Nat → Term) : Term :=
  let j := Term.var (.bound 1)
  let within := ((Term.int 0).le j).and (j.lt (v 7))
  .all 1 .MathInt (within.imp ((Little.get (v 8) j).eq (Little.get (v 11) j)))

def earlier (s a b : Term) : Term :=
  let j := Term.var (.bound 1)
  .all 1 .MathInt ((range a b j).imp (ge128 s j))

macro "localQuantifier" : tactic =>
  `(tactic| (
    intro p ρ _ facts
    have parts := contextParts facts
    simp only [identical,earlier,range,ge128,last,Term.holdsAll,Term.imp,Term.holdsImp,
      Term.holdsAnd,Term.holdsLe,Term.holdsLt,Term.holdsEq,Term.holdsGe,atIndex,
      Term.valInt,Term.valBin,Term.valVar,Valuation.same,Image.numInt,numeric]
    intro d fit
    cases fit with
    | @math n =>
      simp only [fresh,Image.numInt]
      first | exact fun h => parts.eq _ h.1 h.2 | exact parts.after.1.2 _ | exact parts.value.1.2 _))

def quantified (g : Obligation) : List Rule :=
  let v := localSlot g
  [⟨⟨context v,identical v,[]⟩,by
    dsimp only [v]
    localQuantifier⟩,
   ⟨⟨context v,earlier (v 11) (.int 0) (v 7),[]⟩,by
     dsimp only [v]
     localQuantifier⟩,
   ⟨⟨context v,earlier (v 11) (v 7) (v 13),[]⟩,by
     dsimp only [v]
     localQuantifier⟩]

def readContext (v : Nat → Term) :=
  number (v 0) :: (offsets v ++ ends v ++ context v)

structure Field (s r : Bytes) (k n : Int) : Prop extends Parts s r k n where
  keyBound : k ≤ 5
  valBound : n-k ≤ 10

theorem field {v : Nat → Term} {p : Program} {ρ : Valuation}
    (facts : ∀ t ∈ readContext v, t.holds p ρ) :
    Field ((v 8).val p ρ).children ((v 11).val p ρ).children
      ((v 7).val p ρ).num ((v 13).val p ρ).num := by
  simp only [readContext,List.forall_mem_cons,List.forall_mem_append] at facts
  obtain ⟨num,⟨⟨first,second⟩,rest⟩⟩ := facts
  simp [number] at num
  have k := keyBound num.2
  have n := bound ((v 1).val p ρ).num
  simp [offsets,ends,Little.add,valKeySize,valSize,numeric] at first second
  exact ⟨contextParts rest,by grind only [Image.numInt],by grind only [Image.numInt]⟩

def endClaim (s a b e : Term) := (stopAt10 s a e).eq (last b)

def laws (v : Nat → Term) : List Rule :=
  let r := v 11
  let k := v 7
  let n := v 13
  let start := Term.int 0
  let common := readContext v
  [⟨⟨common,rangeFits start k n r,[]⟩,by
    intro p ρ _ facts
    obtain ⟨⟨_,one,two,_⟩,limit,_⟩ := field facts
    simp [rangeFits,r,k,n,start,numeric]
    unfold Shape at one two
    omega⟩,
   ⟨⟨common,rangeFits k n n r,[]⟩,by
     intro p ρ _ facts
     obtain ⟨⟨_,_,two,_⟩,_,limit⟩ := field facts
     simp [rangeFits,r,k,n,numeric]
     unfold Shape at two
     omega⟩,
   ⟨⟨common,endClaim r start k n,[]⟩,by
     intro p ρ _ facts
     obtain ⟨⟨_,one,two,_⟩,limit,_⟩ := field facts
     rw [endClaim,Term.holdsEq,valStop]
     exact stopAt one (Int.le_of_lt two.1.1.1.2) (show ((v 7).val p ρ).num ≤ 0+10 by omega)⟩,
   ⟨⟨common,endClaim r k n n,[k]⟩,by
     intro p ρ typed facts
     obtain ⟨j,good⟩ := typed k (.head _)
     obtain ⟨⟨_,_,two,_⟩,_,limit⟩ := field facts
     rw [endClaim,Term.holdsEq,valStop,good]
     dsimp [k] at good
     rw [good,Image.numInt] at two limit
     exact stopAt two (Int.le_refl _) (show ((v 13).val p ρ).num ≤ j+10 by omega)⟩]

#print axioms quantified
#print axioms laws
end Makoto.S1.Raw.Full.Goal.Erased.Varint
