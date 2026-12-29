import DataErasedRanges

/-! Endpoints of the arithmetic callees, including both alternatives at
    each join. These rules use the same proof meanings as their callers. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Shapes
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

attribute [local instance] words

def zz (t : Term) := Term.app 14 (.cons t .nil)
def unzz (t : Term) := Term.app 15 (.cons t .nil)

theorem zzValue (p : Program) (ρ : Valuation) (t : Term) :
    (zz t).val p ρ = .int (zig (t.val p ρ).num) := rfl

theorem unzzValue (p : Program) (ρ : Valuation) (t : Term) :
    (unzz t).val p ρ = .int (unzig (t.val p ρ).num) := rfl

theorem judgedCases (P : Prop) : judged P = .node (.bool true) [] ∨ judged P = .node (.bool false) [] := by
  rw [judgedYes,judgedNo]
  exact Classical.em _

macro "casesBound" : tactic =>
  `(tactic| (
    intro p ρ _ facts
    dsimp +zetaDelta at facts ⊢
    simp [equals,nonneg,negative,branch,takes,Term.yes,Term.no,numeric,zzValue,unzzValue,zig,unzig] at facts ⊢
    grind only [Image.numInt,judgedYes,judgedNo,judgedCases]))

def encoder (v : Nat → Term) : Checked :=
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let e := v 4
  let f := v 5
  let g := v 6
  let h := v 7
  let j := v 8
  let k := v 9
  let yes := takes (equals b .yes)
  let no := takes (equals b .no)
  ⟨⟨[branch b (nonneg a),yes (equals c a),yes (equals d (.bin .mul c (.int 2))),
    no (equals e (.bin .add a (.int 1))),no (equals f (.neg e)),no (equals g f),
    no (equals h (.bin .mul g (.int 2))),no (equals j (.bin .add h (.int 1))),
    yes (equals k d),no (equals k j)],equals k (zz a),[]⟩,by casesBound⟩

def decoder (v : Nat → Term) : Checked :=
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let e := v 4
  let f := v 5
  let g := v 6
  let h := v 7
  let j := v 8
  let yes := takes (equals d .yes)
  let no := takes (equals d .no)
  ⟨⟨[equals b (.bin .div a (.int 2)),equals c (.bin .mod a (.int 2)),
    branch d (equals c (.int 0)),yes (equals e b),no (equals f b),no (equals g (.neg f)),
    no (equals h (.bin .sub g (.int 1))),yes (equals j e),no (equals j h)],
    equals j (unzz a),[]⟩,by casesBound⟩

def narrowing (v : Nat → Term) : List Checked :=
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let e := v 4
  let f := v 5
  let g := v 6
  let h := v 7
  let low := Term.bin .mod a (.int 4294967296)
  let cut := Term.int 2147483648
  let bit := branch c (.bin .ge b cut)
  let yes := takes (equals c .yes)
  let no := takes (equals c .no)
  [⟨⟨[equals b low,bit,no (equals g b),no (equals h g)],
     takes (.bin .lt low cut) (equals h low),[]⟩,by casesBound⟩,
   ⟨⟨[equals b low,bit,yes (equals d b),yes (equals e (.bin .sub d (.int 4294967296))),
     yes (equals f e),yes (equals h f)],takes (.bin .ge low cut) (equals h (.bin .sub low (.int 4294967296))),
     []⟩,by casesBound⟩]

def widening (v : Nat → Term) : List Checked :=
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let e := v 4
  let f := v 5
  let g := v 6
  let h := v 7
  let bit := branch b (nonneg a)
  let yes := takes (equals b .yes)
  let no := takes (equals b .no)
  [⟨⟨[bit,yes (equals c a),yes (equals h c)],takes (nonneg a) (equals h a),[]⟩,by casesBound⟩,
   ⟨⟨[bit,no (equals d (.bin .add a (.int 1))),no (equals e (.neg d)),no (equals f e),
     no (equals g (.bin .sub (.int 18446744073709551615) f)),no (equals h g)],
     takes (negative a) (equals h (.bin .add a (.int 18446744073709551616))),[]⟩,by casesBound⟩]

#print axioms zzValue
#print axioms unzzValue
#print axioms judgedCases
end Makoto.S1.Raw.Full.Goal.Erased.Interleaved.Table.Shapes
