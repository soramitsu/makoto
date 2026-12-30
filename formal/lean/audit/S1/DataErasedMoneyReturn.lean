import DataErasedMoneySize

/-! Transfer the checked calls' facts to the return and to the guarded
    decimal recursion. The statements hold for any specification
    interpretation. No division rule assumes a nonzero caller input. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Formatter
open Schema Interleaved.Table
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 8500000

def decimal (s n : Term) :=
  Term.app 2 (.cons s (.cons (.int 0) (.cons n .nil)))

def digitsIn (s n : Term) :=
  Term.app 1 (.cons s (.cons (.int 0) (.cons n .nil)))

def first (s : Term) := Term.get (.Int .U8) s (.int 0)
def nonzero (s : Term) := Term.bin .ne (first s) (.int 48)
def positive (n : Term) := Term.bin .gt n (.int 0)

def canonical (s : Term) := Term.app 7 (.cons s .nil)
def amount (s : Term) := Term.app 5 (.cons s .nil)
def region (s n : Term) := Term.part s n (.len s)
def fields (s n : Term) := Term.part s (.int 0) n

macro "formatterPost" : tactic =>
  `(tactic| (
    intro meaning p ρ _ h
    dsimp +zetaDelta at h ⊢
    simp [positive,nonzero,first,canonical,amount,region,fields,digitsIn,decimal,
      Term.holdsApp,Term.valApp,large,inside,sameSize,word,unsigned,space,writes,
      counted,plus,minus,divBy,width,Term.yes,Term.no,numeric] at h ⊢
    grind only [Image.numInt,Image.childrenNode,Subrange.unchanged,Shapes.judgedYes]))

def returned (v : Nat → Term) : List Rule :=
  let fresh := v 23
  let saved := v 24
  let result := v 25
  let endAt := plus (v 6) 3
  let facts := [result.eq endAt,saved.eq (fields fresh endAt)]
  let claimed := fields fresh result
  [⟨⟨canonical saved :: facts,canonical claimed,[]⟩,by formatterPost⟩,
   ⟨⟨(amount saved).eq (v 0) :: facts,(amount claimed).eq (v 0),[]⟩,by formatterPost⟩,
   ⟨⟨[result.eq endAt,(region fresh endAt).eq (.part (v 1) endAt (.len fresh))],
      (region fresh result).eq (.part (v 1) result (.len fresh)),[]⟩,by formatterPost⟩]

def leading (v : Nat → Term) : List Rule :=
  let n := v 2
  let w := v 6
  let a := v 7
  let xs := v 8
  let saved := v 9
  let leading := Term.bin .or (w.eq (.int 1)) (nonzero xs)
  let widthKnown := [counted (v 4) n,(v 5).eq (v 4),w.eq (v 5)]
  let small := (n.lt (.int 10)).imp ((width n).eq (.int 1))
  [⟨⟨small :: (positive n).imp (nonzero a) :: xs.eq a :: widthKnown,leading,[]⟩,by formatterPost⟩,
   ⟨⟨[saved.eq xs,xs.eq a,(digitsIn a w).and ((decimal a w).eq n),leading],
     (digitsIn saved w).and (.bin .or (w.eq (.int 1)) (nonzero saved)),[]⟩,by formatterPost⟩]

def descent (v : Nat → Term) : List Rule :=
  let n := v 2
  let endAt := v 1
  let last := v 3
  let recur := v 9
  let sub := v 10
  let tail := v 12
  let data := v 0
  let facts := [recur.eq (.test false (.bin .ge n (.int 10))),recur.eq .yes,sub.eq (divBy n 10)]
  let length := [writes endAt n data,last.eq (minus endAt 1),sameSize (v 11) (v 8),
    (v 8).eq (.set false data (v 4) (v 7)),tail.eq (v 11)]
  [⟨⟨facts,((Term.int 0).le n).and (sub.lt n),[]⟩,by formatterPost⟩,
   ⟨⟨length,inside (.int 0) tail,[]⟩,by formatterPost⟩,
   ⟨⟨length,inside last tail,[]⟩,by formatterPost⟩,
   ⟨⟨(positive sub).imp (nonzero (v 11)) :: tail.eq (v 11) :: facts,nonzero tail,[]⟩,by formatterPost⟩]

def finalRules (v : Nat → Term) := returned v ++ leading v ++ descent v
def finals (g : Obligation) := (finalRules (Shapes.slot g)).any fun q => q.val.applies g

theorem result [Meaning] {p : Program} {g : Obligation} (ok : finals g = true) : g.Valid p := by
  obtain ⟨q,_,yes⟩ := List.any_eq_true.mp ok
  exact Shapes.Pattern.sound (q.property _) yes

#print axioms returned
#print axioms leading
#print axioms descent
#print axioms result
end Makoto.S1.Raw.Full.Goal.Erased.Formatter
