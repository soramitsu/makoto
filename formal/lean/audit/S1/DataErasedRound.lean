import DataErasedEnds

/-! The ghost branch facts needed by the two callers. In a row with
    an integer variable on the right of an equality we need its carrier,
    not just the numeric projection of an arbitrary image. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Shapes
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

attribute [local instance] words

theorem intEq (a b : Int) : (Image.int a = .int b) = (a = b) := by
  simp [Image.int]

macro "solveBranch" : tactic =>
  `(tactic| (
    intro p ρ inputs facts
    dsimp +zetaDelta at inputs facts ⊢
    simp [signed,equals,nonneg,negative,branch,takes,Term.yes,Term.no,numeric,zzValue,unzzValue,zig,unzig]
      at inputs facts ⊢
    grind only [Image.numInt,intEq,judgedYes,judgedNo,judgedCases]))

def parity (v : Nat → Term) : List Checked :=
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let u := nonneg a
  let flip := Term.not u
  let even := equals d (.bin .mul (.int 2) a)
  let odd := equals d (.bin .sub (.bin .mul (.int (-2)) a) (.int 1))
  let low := Term.bin .mod d (.int 2)
  let half := Term.bin .div d (.int 2)
  let back := Term.bin .sub (.neg a) (.int 1)
  [⟨⟨[equals b (zz a),equals c b,equals d c,u],even,[]⟩,by solveBranch⟩,
   ⟨⟨[equals b (zz a),equals c b,equals d c,flip],odd,[]⟩,by solveBranch⟩,
   ⟨⟨[even],equals low (.int 0),[]⟩,by solveBranch⟩,
   ⟨⟨[odd],equals low (.int 1),[]⟩,by solveBranch⟩,
   ⟨⟨[even],equals half a,[a]⟩,by solveBranch⟩,
   ⟨⟨[odd],equals half back,[]⟩,by solveBranch⟩]

def recovered (v : Nat → Term) : Checked :=
  let a := v 0
  let d := v 3
  let e := v 4
  let f := v 5
  let g := v 6
  let h := v 7
  let low := Term.bin .mod d (.int 2)
  let half := Term.bin .div d (.int 2)
  let back := Term.bin .sub (.neg a) (.int 1)
  let positive := takes (nonneg a)
  let negative := takes (.not (nonneg a))
  ⟨⟨[equals e (unzz d),equals f e,equals g f,
    positive (equals low (.int 0)),positive (equals half a),
    negative (equals low (.int 1)),negative (equals half back),branch h (equals g a)],
    equals h .yes,[a]⟩,by solveBranch⟩

def residue (v : Nat → Term) : List Checked :=
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let e := v 4
  let small := signed 2147483648 a
  let size := Term.int 4294967296
  let lifted := Term.bin .add a size
  let low := Term.bin .mod e size
  let wide := equals e (.bin .add lifted (.bin .mul (.int 4294967295) size))
  let shifted := equals c (.bin .add b (.int 18446744073709551616))
  let neg := negative a
  let pos := Term.not neg
  [⟨⟨[equals b a,takes (negative b) shifted,equals d c,equals e d,neg],wide,[]⟩,by solveBranch⟩,
   ⟨⟨[small,neg,wide],equals low lifted,[]⟩,by solveBranch⟩,
   ⟨⟨[equals b a,takes (nonneg b) (equals c b),equals d c,equals e d,pos],equals e a,[]⟩,
     by solveBranch⟩,
   ⟨⟨[small,pos,equals e a],equals low a,[a]⟩,by solveBranch⟩]

def narrowed (v : Nat → Term) : Checked :=
  let a := v 0
  let e := v 4
  let f := v 5
  let g := v 6
  let h := v 7
  let j := v 8
  let size := Term.int 4294967296
  let cut := Term.int 2147483648
  let low := Term.bin .mod e size
  let whenSmall := takes (.bin .lt low cut) (equals f low)
  let whenLarge := takes (.bin .ge low cut) (equals f (.bin .sub low size))
  let neg := negative a
  ⟨⟨[signed 2147483648 a,whenSmall,whenLarge,equals g f,equals h g,
    takes neg (equals low (.bin .add a size)),takes (.not neg) (equals low a),
    branch j (equals h a)],equals j .yes,[a]⟩,by solveBranch⟩

#print axioms intEq
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Shapes
