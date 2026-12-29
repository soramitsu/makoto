import DataErasedPatterns

/-! Range checks along both branches of the signed encoder and decoder.
    The width parameter is one more than the largest signed value. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Shapes
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

attribute [local instance] words

def signed (w : Int) (t : Term) : Term :=
  .bin .and (.bin .le (.int (-w)) t) (.bin .le t (.int (w-1)))

def unsigned (w : Int) (t : Term) : Term :=
  .bin .and (.bin .le (.int 0) t) (.bin .le t (.int (2*w-1)))

def equals (a b : Term) := Term.bin .eq a b
def nonneg (a : Term) := Term.bin .ge a (.int 0)
def negative (a : Term) := Term.bin .lt a (.int 0)
def branch (b c : Term) := equals b (.test false c)
def takes (c d : Term) := Term.bin .imp c d

macro "scalarBounds" : tactic =>
  `(tactic| (
    intro p ρ _ facts
    dsimp +zetaDelta at facts ⊢
    simp [signed,unsigned,equals,nonneg,negative,branch,takes,Term.yes,Term.no,numeric] at facts ⊢
    grind only [Image.numInt,judgedYes,judgedNo]))

def forward (w : Int) (positive : 0 < w) (v : Nat → Term) : List Checked :=
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let e := v 4
  let f := v 5
  let bounds := signed w a
  let bit := branch b (nonneg a)
  let yes := equals b .yes
  let no := equals b .no
  let up := Term.bin .add a (.int 1)
  let double := Term.bin .mul e (.int 2)
  [⟨⟨[bounds,bit,yes],unsigned w a,[]⟩,by scalarBounds⟩,
   ⟨⟨[bounds,bit,yes,equals c a],unsigned w (.bin .mul c (.int 2)),[]⟩,by scalarBounds⟩,
   ⟨⟨[bounds,bit,no],signed w up,[]⟩,by scalarBounds⟩,
   ⟨⟨[bounds,bit,no,equals c up],signed w (.neg c),[]⟩,by scalarBounds⟩,
   ⟨⟨[bounds,bit,no,equals c up,equals d (.neg c)],unsigned w d,[]⟩,by scalarBounds⟩,
   ⟨⟨[bounds,bit,no,equals c up,equals d (.neg c),equals e d],unsigned w double,[]⟩,by scalarBounds⟩,
   ⟨⟨[bounds,bit,no,equals c up,equals d (.neg c),equals e d,equals f double],
     unsigned w (.bin .add f (.int 1)),[]⟩,by scalarBounds⟩,
   ⟨⟨[unsigned w e],unsigned w (.bin .sub (.int (2*w-1)) e),[]⟩,by scalarBounds⟩]

def backward (w : Int) (positive : 0 < w) (v : Nat → Term) : List Checked :=
  let a := v 0
  let b := v 1
  let e := v 4
  let f := v 5
  let bounds := unsigned w a
  let half := equals b (.bin .div a (.int 2))
  [⟨⟨[bounds,half],signed w b,[]⟩,by scalarBounds⟩,
   ⟨⟨[bounds,half,equals e b],signed w (.neg e),[]⟩,by scalarBounds⟩,
   ⟨⟨[bounds,half,equals e b,equals f (.neg e)],signed w (.bin .sub f (.int 1)),[]⟩,by scalarBounds⟩]

def conversion (v : Nat → Term) : List Checked :=
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let e := v 4
  let cut := 2147483648
  let modulus := 4294967296
  let wide := signed 9223372036854775808
  let small := signed cut
  let low := equals b (.bin .mod a (.int modulus))
  let bit := branch c (.bin .ge b (.int cut))
  let above := equals c .yes
  let below := equals c .no
  let sub := Term.bin .sub d (.int modulus)
  [⟨⟨[small a],wide a,[]⟩,by scalarBounds⟩,
   ⟨⟨[low],wide b,[]⟩,by scalarBounds⟩,
   ⟨⟨[low,equals d b],wide sub,[]⟩,by scalarBounds⟩,
   ⟨⟨[low,bit,above,equals d b,equals e sub],small e,[]⟩,by scalarBounds⟩,
   ⟨⟨[low,bit,below],small b,[]⟩,by scalarBounds⟩]

def nonzero (d : Int) (pos : 0 < d) : Checked :=
  ⟨⟨[],.bin .ne (.int d) (.int 0),[]⟩,by
    intro p ρ _ _
    simp [Image.int]
    omega⟩

def ranges (v : Nat → Term) : List Checked :=
  let steps := fun w pos => forward w pos v ++ backward w pos v
  let shifted := fun k => v (if k < 2 then k else k+1)
  [nonzero 2 (by decide),nonzero 4294967296 (by decide)] ++
  steps 2147483648 (by decide) ++ steps 9223372036854775808 (by decide) ++
  forward 9223372036854775808 (by decide) shifted ++ conversion v

def bounds (g : Obligation) := (ranges (slot g)).any fun q => q.val.applies g

theorem bounded {g : Obligation} {p : Program} (ok : bounds g = true) : g.Valid p :=
  checked ok

#print axioms bounded
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Shapes
