import DataErasedLittleEquations

/-! Integer and length rules for a pair of writes.
    All facts and the claim are checked against the original question. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Little
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192

attribute [local instance] words
abbrev Rule := { q : Interleaved.Table.Shapes.Pattern // q.Valid }

def unsigned (x : Term) (limit : Int) : Term :=
  ((Term.int 0).le x).and (x.le (.int limit))

abbrev word (x : Term) := unsigned x 18446744073709551615
abbrev half (x : Term) := unsigned x 4294967295
abbrev radix := Term.int 4294967296

def decomposition (v : Nat → Term) := (v 2).eq (add (v 4) (mul radix (v 6)))

def splitWord (v : Nat → Term) : List Rule :=
  let x := v 2
  let rem := (v 3).eq (.bin .mod x radix)
  let quot := (v 5).eq (.bin .div x radix)
  [⟨⟨[],radix.ne (.int 0),[]⟩,by intro p ρ _ _; simp [radix,Image.int]⟩,
   ⟨⟨[rem],half (v 3),[]⟩,by
     intro p ρ _ facts
     simp [rem,radix,numeric] at facts
     simp [half,unsigned,facts]; omega⟩,
   ⟨⟨[word x,quot],half (v 5),[]⟩,by
     intro p ρ _ facts
     simp [word,unsigned,quot,radix,numeric] at facts
     obtain ⟨range,eq⟩ := facts
     simp [half,unsigned,eq]; omega⟩,
   ⟨⟨[rem,(v 4).eq (v 3),quot,(v 6).eq (v 5)],decomposition v,[x]⟩,by
     intro p ρ ints facts
     obtain ⟨n,exactX⟩ := ints x (.head _)
     simp [rem,quot,radix,numeric,exactX] at facts
     obtain ⟨a,b,c,d⟩ := facts
     simp [decomposition,add,mul,radix,x] at exactX ⊢
     rw [exactX,b,d,a,c]
     simp [numeric,Image.int]
     omega⟩]

abbrev plus (a : Term) (n : Int) := add a (.int n)
def room (s a : Term) (n : Int) := (plus a n).le (.len s)
def window (v : Nat → Term) := ((v 1).le (v 18)).and ((v 18).lt (v 11))

def firstHalf (v : Nat → Term) : List Term :=
  [(v 7).eq (plus (v 1) 4),(v 10).eq (v 7),(v 11).eq (v 10)]
def secondHalf (v : Nat → Term) : List Term :=
  [(v 13).eq (plus (v 11) 4),(v 16).eq (v 13),(v 17).eq (v 16)]

def firstSize (v : Nat → Term) : List Term :=
  [((Term.len (v 8)).eq (.len (v 0))),(v 9).eq (v 8)]
def secondSize (v : Nat → Term) : List Term :=
  [((Term.len (v 14)).eq (.len (v 9))),(v 15).eq (v 14)]

def bothFit (v : Nat → Term) : Term :=
  ((((Term.int 0).le (v 1)).and ((v 1).le (v 11))).and ((v 11).le (.len (v 12)))).and
    ((v 11).le (.len (v 15)))

def order (v : Nat → Term) := ((v 1).le (v 11)).and ((v 11).le (v 17))

macro "writeSizes" : tactic =>
  `(tactic| (
    intro p ρ _ facts
    simp [firstSize,secondSize,firstHalf,secondHalf,word,unsigned,window,plus,add,room,numeric] at facts
    simp [bothFit,order,room,plus,add,numeric,Term.inside]
    grind only [Image.numInt]))

def lengths (v : Nat → Term) : List Rule :=
  let fits := room (v 0) (v 1) 8
  let fixed := [word (v 1),fits] ++ firstHalf v ++ firstSize v
  let old := (v 12).eq (v 9)
  [⟨⟨[fits],room (v 0) (v 1) 4,[]⟩,by dsimp [fits]; writeSizes⟩,
   ⟨⟨fixed,room (v 9) (v 11) 4,[]⟩,by dsimp [fixed,fits]; writeSizes⟩,
   ⟨⟨fixed ++ [old,window v],(v 18).inside (v 12),[]⟩,by dsimp [fixed,fits,old]; writeSizes⟩,
   ⟨⟨fixed ++ secondSize v ++ [window v],(v 18).inside (v 15),[]⟩,by dsimp [fixed,fits]; writeSizes⟩,
   ⟨⟨fixed ++ secondSize v ++ [old],bothFit v,[]⟩,by dsimp [fixed,fits,old]; writeSizes⟩,
   ⟨⟨[word (v 1),fits] ++ firstSize v ++ secondSize v,((Term.int 0).le (v 1)).and (room (v 15) (v 1) 8),[]⟩,
     by dsimp [fits]; writeSizes⟩,
   ⟨⟨firstHalf v ++ secondHalf v,order v,[]⟩,by writeSizes⟩,
   ⟨⟨firstHalf v ++ secondHalf v,(v 17).eq (plus (v 1) 8),[]⟩,by writeSizes⟩]

theorem selected {p : Program} {g : Obligation} {rules : List Rule}
    (yes : rules.any (fun r => r.val.applies g) = true) : g.Valid p := by
  obtain ⟨r,_,seen⟩ := List.any_eq_true.mp yes
  exact Interleaved.Table.Shapes.Pattern.sound r.property seen

#print axioms selected
end Makoto.S1.Raw.Full.Goal.Erased.Little
