import DataErasedLittleLaws

/-! Arithmetic rules for the four-byte callee. Each group consumes only
    the indicated premises of the actual obligation. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Little
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
attribute [local instance] words

def group (needs asks : List Term)
    (proof : ∀ p ρ, (∀ t ∈ needs, t.holds p ρ) → ∀ t ∈ asks, t.holds p ρ) : List Rule :=
  asks.attach.map fun t => ⟨⟨needs,t.val,[]⟩,fun p ρ _ h => proof p ρ h _ t.property⟩

abbrev base := Term.int 256
abbrev byteRange (t : Term) := unsigned t 255
abbrev next (x y : Term) := y.eq (.bin .div x base)
abbrev remainder (x r : Term) := r.eq (.bin .mod x base)
abbrev cons (r z : Term) := add r (mul base z)

def digit (x y r b : Term) : List Rule :=
  [⟨⟨[remainder x r],byteRange r,[]⟩,by
    intro p ρ _ facts
    simp [remainder,base,numeric] at facts
    simp [byteRange,unsigned,facts]; omega⟩,
   ⟨⟨[next x y,remainder x r,b.eq r],x.eq (cons b y),[x]⟩,by
    intro p ρ ints facts
    obtain ⟨n,exactX⟩ := ints x (.head _)
    simp [remainder,next,base,exactX,numeric] at facts
    obtain ⟨a,c,d⟩ := facts
    simp [cons,add,mul,base,numeric,exactX,d,a,c,Image.int]
    omega⟩]

def digits (v : Nat → Term) : List Rule :=
  digit (v 2) (v 3) (v 6) (v 7) ++ digit (v 3) (v 4) (v 8) (v 9) ++
  digit (v 4) (v 5) (v 10) (v 11) ++
  [⟨⟨[],base.ne (.int 0),[]⟩,by intro p ρ _ _; simp [base,Image.int]⟩,
   ⟨⟨[half (v 2),next (v 2) (v 3),next (v 3) (v 4),next (v 4) (v 5)],byteRange (v 5),[]⟩,by
     intro p ρ _ facts
     simp [half,unsigned,next,base,numeric] at facts
     obtain ⟨range,a,b,c⟩ := facts
     simp [byteRange,unsigned,c,b,a]; omega⟩]

def sizeFact (s : Term) : Term :=
  let j := Term.var (.bound 0)
  let checked := Term.all 0 .MathInt (((Term.int 0).le j).imp ((j.lt (.len s)).imp (byteRange (get s j))))
  ((Term.int 0).le (.len s)).and (((Term.len s).le (.int 18446744073709551615)).and checked)

def fits (s a : Term) : List Rule :=
  group [sizeFact s,word a,room s a 4]
    [word (plus a 1),word (plus a 2),word (plus a 3),word (plus a 4)] (by
      intro p ρ facts
      simp [word,unsigned,sizeFact,plus,room,add,numeric] at facts ⊢
      omega)

@[simp] theorem replacedSize (xs : Bytes) (i : Int) (v : Image) :
    (replace xs i v).length = xs.length := by unfold replace; split <;> simp

def store (old x b now : Term) := now.eq (.set false old x b)
def updates (v : Nat → Term) :=
  [store (v 0) (v 13) (v 7) (v 14), store (v 14) (v 16) (v 9) (v 17),
   store (v 17) (v 19) (v 11) (v 20), store (v 20) (v 22) (v 12) (v 23)]

def width (v : Nat → Term) := [word (v 1),room (v 0) (v 1) 4]

macro "checkWidth" : tactic =>
  `(tactic| (
    intro p ρ _ facts
    simp [width,word,unsigned,store,plus,add,room,numeric] at facts
    simp [plus,add,numeric]
    grind only [Image.numInt,replacedSize,Image.children]))

def indexChecks (v : Nat → Term) : List Rule :=
  let s := v 0
  let a := v 1
  let first := store s (v 13) (v 7) (v 14)
  let second := store (v 14) (v 16) (v 9) (v 17)
  let third := store (v 17) (v 19) (v 11) (v 20)
  let ok := room s a 4
  [⟨⟨[ok],a.lt (.len s),[]⟩,by
    intro p ρ _ facts; simp [ok,room,plus,add,numeric] at facts; simp; omega⟩,
   ⟨⟨[ok,first,(v 15).eq (plus a 1)],(v 15).lt (.len (v 14)),[]⟩,by
    dsimp [ok,first]; checkWidth⟩,
   ⟨⟨[ok,first,second,(v 18).eq (plus a 2)],(v 18).lt (.len (v 17)),[]⟩,by
    dsimp [ok,first,second]; checkWidth⟩,
   ⟨⟨[ok,first,second,third,(v 21).eq (plus a 3)],(v 21).lt (.len (v 20)),[]⟩,by
    dsimp [ok,first,second,third]; checkWidth⟩]

def finalSize (v : Nat → Term) : List Rule :=
  let a := v 1
  let out := v 23
  group (width v ++ updates v)
    [a.inside out,(plus a 1).inside out,(plus a 2).inside out,(plus a 3).inside out,
      ((Term.int 0).le a).and (room out a 4)] (by
      intro p ρ facts
      simp [width,word,unsigned,updates,store,plus,add,room,numeric] at facts
      obtain ⟨pos,len,b,c,d,e⟩ := facts
      simp [Image.children] at len
      simp [a,out,Term.inside,plus,room,add,numeric,e,d,c,b,Image.children]
      omega)

#print axioms replacedSize
end Makoto.S1.Raw.Full.Goal.Erased.Little
