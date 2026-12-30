import DataErasedLastIndex

/-! Checked arithmetic for a decimal formatter. All indices below
    select candidates. An accepted question must have that exact
    claim and supply each premise, including the checked result of a
    call whenever the width bound is used. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Formatter
open Schema Interleaved.Table
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6600000

def unsigned (t : Term) (hi : Int) := ((Term.int 0).le t).and (t.le (.int hi))
def byte (t : Term) := unsigned t 255
def word (t : Term) := unsigned t 18446744073709551615
def large (t : Term) := unsigned t 340282366920938463463374607431768211455
def divBy (t : Term) (n : Int) := Term.bin .div t (.int n)
def modBy (t : Term) (n : Int) := Term.bin .mod t (.int n)
def plus (t : Term) (n : Int) := Term.bin .add t (.int n)
def minus (t : Term) (n : Int) := Term.bin .sub t (.int n)
def ascii (t : Term) := Term.bin .add (.int 48) t
def width (n : Term) := Term.app 8 (.cons n .nil)
def counted (x n : Term) := ((x.eq (width n)).and ((Term.int 1).le x)).and (x.le (.int 37))
def space (x xs : Term) := ((Term.int 1).le x).and (x.le (.len xs))
def writes (x n xs : Term) := (space x xs).and (x.eq (width n))

abbrev Rule := { q : Shapes.Pattern // ∀ m : Meaning, @Shapes.Pattern.Valid m q }

macro "formatterRule" : tactic =>
  `(tactic| (
    intro m p ρ _ facts
    dsimp +zetaDelta at facts ⊢
    simp [byte,word,large,unsigned,divBy,modBy,plus,minus,ascii,counted,space,writes,numeric] at facts ⊢
    grind only [Image.numInt]))

def common (v : Nat → Term) : List Rule :=
  let n := v 2
  [⟨⟨[],.bin .ne (.int 10) (.int 0),[]⟩,by intro m p ρ _ _;simp [Image.int]⟩,
   ⟨⟨[],.bin .ne (.int 100) (.int 0),[]⟩,by intro m p ρ _ _;simp [Image.int]⟩,
   ⟨⟨[large n],.bin .ge n (.int 0),[]⟩,by formatterRule⟩,
   ⟨⟨[large n],.bin .ge (divBy n 10) (.int 0),[]⟩,by formatterRule⟩]

def digits (x m b : Term) : List Rule :=
  let digit := m.eq (modBy x 10)
  [⟨⟨[digit],byte m,[]⟩,by formatterRule⟩,
   ⟨⟨[digit,b.eq m],byte (ascii b),[]⟩,by formatterRule⟩]

def fraction (v : Nat → Term) : List Rule :=
  let m := v 0
  let units := v 2
  let cents := v 3
  let rem := cents.eq (modBy m 100)
  let tens := (v 14).eq (divBy cents 10)
  [⟨⟨[large m,units.eq (divBy m 100)],units.le (.int 3402823669209384634633746074317682114),[]⟩,
     by formatterRule⟩,
   ⟨⟨[rem,tens],byte (v 14),[]⟩,by formatterRule⟩,
   ⟨⟨[rem,tens,(v 15).eq (v 14)],byte (ascii (v 15)),[]⟩,by formatterRule⟩] ++
  digits cents (v 20) (v 21)

def positions (v : Nat → Term) : List Rule :=
  let source := v 4
  let w := v 6
  let facts := [counted source (v 2),(v 5).eq source,w.eq (v 5)]
  [⟨⟨facts,word (plus w 1),[]⟩,by formatterRule⟩,
   ⟨⟨facts,word (plus w 2),[]⟩,by formatterRule⟩,
   ⟨⟨facts,word (plus w 3),[]⟩,by formatterRule⟩,
   ⟨⟨(v 25).eq (plus w 3) :: facts,(v 25).le (.int 40),[]⟩,by formatterRule⟩]

def decrement (v : Nat → Term) : List Rule :=
  let n := v 2
  let size := v 1
  let ok := writes size n (v 0)
  [⟨⟨[word size,ok],word (minus size 1),[]⟩,by formatterRule⟩,
   ⟨⟨[ok,(v 3).eq (minus size 1)],(v 3).lt (.len (v 0)),[]⟩,by formatterRule⟩] ++
  digits n (v 5) (v 6)

def rules (v : Nat → Term) := common v ++ fraction v ++ positions v ++ decrement v

def accepts (g : Obligation) := (rules (Shapes.slot g)).any fun q => q.val.applies g

theorem valid [Meaning] {p : Program} {g : Obligation} (ok : accepts g = true) : g.Valid p := by
  obtain ⟨q,_,yes⟩ := List.any_eq_true.mp ok
  exact Shapes.Pattern.sound (q.property _) yes

#print axioms common
#print axioms digits
#print axioms fraction
#print axioms positions
#print axioms decrement
#print axioms valid
end Makoto.S1.Raw.Full.Goal.Erased.Formatter
