import DataErasedMoney

/-! Carry the caller's space requirement through the decimal width
    result and the three successive writes. Preserve length even for a
    buffer with room to spare. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Formatter
open Schema Interleaved.Table
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8500000

def within (left right xs : Term) :=
  Term.allOf [.le (.int 0) left,left.le right,right.le (.len xs)]

def inside (i xs : Term) := ((Term.int 0).le i).and (i.lt (.len xs))
def sameSize (x y : Term) := (Term.len x).eq (.len y)

def room (m xs : Term) :=
  ((Term.int 0).lt m).and (.bin .or ((Term.int 40).le (.len xs))
    ((plus (width (divBy m 100)) 3).le (.len xs)))

def limit (m n xs : Term) := (n.eq (plus (width (divBy m 100)) 3)).and (n.le (.len xs))

macro "formatterSpace" : tactic =>
  `(tactic| (
    intro meaning p ρ _ h
    dsimp +zetaDelta at h ⊢
    simp [within,inside,sameSize,room,limit,word,unsigned,space,writes,counted,plus,minus,divBy,width,
      Term.allOf,Term.valApp,numeric] at h ⊢
    grind only [Image.numInt,Image.childrenNode,Subrange.unchanged]))

def formatContract (v : Nat → Term) : List Rule :=
  let m := v 0
  let n := v 2
  let after := v 3
  let facts := [word n,limit m n after]
  [⟨⟨facts,within (.int 0) n after,[]⟩,by formatterSpace⟩,
   ⟨⟨facts,within n (.len after) after,[]⟩,by formatterSpace⟩,
   ⟨⟨sameSize after (v 1) :: facts,within n (.len after) (v 1),[]⟩,by formatterSpace⟩]

def writerContract (v : Nat → Term) : List Rule :=
  let size := v 1
  let n := v 2
  let after := v 3
  let j := v 4
  let facts := [writes size n (v 0),sameSize after (v 0)]
  let bounded := (size.le j).and (j.lt (.len after))
  [⟨⟨facts,inside (.int 0) after,[]⟩,by formatterSpace⟩,
   ⟨⟨bounded :: facts,inside j after,[]⟩,by formatterSpace⟩,
   ⟨⟨bounded :: facts,inside j (v 0),[]⟩,by formatterSpace⟩]

def calls (v : Nat → Term) : List Rule :=
  let w := v 6
  let amount := v 0
  let xs := v 1
  let unit := v 2
  let facts := [room amount xs,unit.eq (divBy amount 100),counted (v 4) unit,
    (v 5).eq (v 4),w.eq (v 5)]
  let returned := [sameSize (v 7) xs,(v 8).eq (v 7)] ++ facts
  let afterPoint := [(v 12).eq (plus w 1),(v 11).eq (.set false (v 8) (v 10) (.int 46))] ++ returned
  let afterTens := [(v 18).eq (plus w 2),(v 17).eq (.set false (v 11) (v 13) (v 16))] ++ afterPoint
  let afterOnes := (v 23).eq (.set false (v 17) (v 19) (v 22)) :: afterTens
  [⟨⟨facts,writes w unit xs,[]⟩,by formatterSpace⟩,
   ⟨⟨returned,inside (.int 0) (v 8),[]⟩,by formatterSpace⟩,
   ⟨⟨returned,w.lt (.len (v 8)),[]⟩,by formatterSpace⟩,
   ⟨⟨afterPoint,(v 12).lt (.len (v 11)),[]⟩,by formatterSpace⟩,
   ⟨⟨afterTens,(v 18).lt (.len (v 17)),[]⟩,by formatterSpace⟩,
   ⟨⟨afterOnes,(((Term.int 0).le (plus w 3)).and ((plus w 3).le (.len (v 23)))).and (sameSize (v 23) xs),[]⟩,by formatterSpace⟩,
   ⟨⟨(v 25).eq (plus w 3) :: afterOnes,limit amount (v 25) (v 23),[]⟩,by formatterSpace⟩]

def sizeRules (v : Nat → Term) := formatContract v ++ writerContract v ++ calls v

def sizes (g : Obligation) := (sizeRules (Shapes.slot g)).any fun q => q.val.applies g

theorem sized [Meaning] {p : Program} {g : Obligation} (ok : sizes g = true) : g.Valid p := by
  obtain ⟨q,_,yes⟩ := List.any_eq_true.mp ok
  exact Shapes.Pattern.sound (q.property _) yes

#print axioms formatContract
#print axioms writerContract
#print axioms calls
#print axioms sized
end Makoto.S1.Raw.Full.Goal.Erased.Formatter
