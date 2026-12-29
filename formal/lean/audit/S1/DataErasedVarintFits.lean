import DataErasedVarintModel

/-! Bounds for the key length, value length and two reads. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

attribute [local instance] wire

def number (n : Term) := ((Term.int 1).le n).and (n.le (.int 536870911))
def newArray (s : Term) := s.eq (.fill 15 (.int 0))
def offsets (v : Nat → Term) : List Term :=
  [(v 3).eq (Little.add (.int 0) (keySize (v 0))),(v 6).eq (v 3),(v 7).eq (v 6)]
def ends (v : Nat → Term) : List Term :=
  [(v 9).eq (Little.add (v 7) (size (v 1))),(v 12).eq (v 9),(v 13).eq (v 12)]
def sizes (v : Nat → Term) : List Term :=
  [newArray (v 2),(Term.len (v 4)).eq (.len (v 2)),(v 5).eq (v 4)]

def keyFits (v : Nat → Term) : List Rule :=
  let num := number (v 0)
  [⟨⟨[num],num.and ((Term.int 0).lt (.int 8)),[]⟩,by
    intro p ρ _ facts
    simp at facts
    exact (Term.holdsAnd (p := p)).mpr ⟨facts,by simp⟩⟩,
   ⟨⟨[num,newArray (v 2)],(Little.add (.int 0) (keySize (v 0))).le (.len (v 2)),[]⟩,by
     intro p ρ _ facts
     simp [num,number,newArray] at facts
     have h := keyBound facts.1.2
     simp [Little.add,numeric,valKeySize,facts.2,Image.children]
     omega⟩,
   ⟨⟨num :: sizes v ++ offsets v,(Little.add (v 7) (size (v 1))).le (.len (v 5)),[]⟩,by
     intro p ρ _ facts
     simp [num,number,sizes,newArray,offsets,valKeySize,Little.add,numeric] at facts
     obtain ⟨h,arr,len,tmp,x,y,z⟩ := facts
     have fits := keyBound h.2
     have limit := bound ((v 1).val p ρ).num
     rw [arr] at len
     change (((v 4).val p ρ).children.length : Int) = 15 at len
     simp [Little.add,numeric,valSize,tmp,z,y,x]
     omega⟩]

def overflow (v : Nat → Term) : List Rule :=
  [⟨⟨[number (v 0)],Little.word (v 0),[]⟩,by
    intro p ρ _ facts
    simp [number] at facts
    simp [Little.word,Little.unsigned]; omega⟩,
   ⟨⟨[number (v 0),(v 22).eq (v 0)],Little.word (Little.mul (v 22) (.int 8)),[]⟩,by
     intro p ρ _ facts
     simp [number] at facts
     simp [Little.word,Little.unsigned,Little.mul,numeric,facts.2]; omega⟩]

def mirrors (v : Nat → Term) : List Term :=
  [(v 5).eq (v 4),(v 8).eq (v 5),(v 11).eq (v 10),
    (v 6).eq (v 3),(v 7).eq (v 6),(v 12).eq (v 9),(v 13).eq (v 12)]

def forms (v : Nat → Term) : List Term :=
  [shape (v 4) (.int 0) (v 3),shape (v 10) (v 7) (v 9)] ++ mirrors v

def range (a b j : Term) := (a.le j).and (j.lt (last b))
def window (v : Nat → Term) := range (.int 0) (v 7) (v 14)

def fits (s k n : Term) := (k.le n).and (n.le (.len s))

def roomBoth (v : Nat → Term) :=
  let k := v 7
  ((((Term.int 0).le (.int 0)).and ((Term.int 0).le k)).and (k.le (.len (v 8)))).and
    (k.le (.len (v 11)))

def rangeFits (a b n s : Term) :=
  ((((((Term.int 0).le a).and (a.le a)).and (a.lt b)).and (b.le n)).and (b.le (.len s))).and
    ((Term.bin .sub b a).le (.int 10))

macro "fitField" : tactic =>
  `(tactic| (
    intro p ρ _ facts
    simp [forms,mirrors,holdsShape,Shape,window,range,last,numeric] at facts
    simp [roomBoth,rangeFits,Term.inside,fits,last,numeric]
    grind only [Image.numInt]))

def bounds (v : Nat → Term) : List Rule :=
  [⟨⟨forms v,roomBoth v,[]⟩,by fitField⟩,
   ⟨⟨window v :: forms v,(v 14).inside (v 11),[]⟩,by fitField⟩,
   ⟨⟨window v :: forms v,(v 14).inside (v 8),[]⟩,by fitField⟩,
   ⟨⟨forms v,(last (v 7)).inside (v 11),[]⟩,by fitField⟩,
   ⟨⟨forms v,(last (v 7)).inside (v 8),[]⟩,by fitField⟩,
   ⟨⟨(v 14).eq (.int 0) :: forms v,fits (v 11) (v 14) (v 13),[]⟩,by fitField⟩]

#print axioms keyFits
#print axioms bounds
end Makoto.S1.Raw.Full.Goal.Erased.Varint
