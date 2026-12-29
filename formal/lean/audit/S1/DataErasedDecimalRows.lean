import DataErasedDecimal

/-! Regenerate both the lemma laws and the caller obligations. Premises
    come from each decoded program point, including the saved loop state. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Decimal
open Schema Interleaved.Table Interleaved.Table.Shapes
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

attribute [local instance] decimal

abbrev Rule := {q : Shapes.Pattern // q.Valid}

def between (x : Term) := Term.bin .and (.bin .le (.int 1) x) (.bin .le x (.int 37))

def enough (x : Term) := Term.bin .le x (.int limit)

def legal (x : Term) := Term.bin .and (.bin .le (.int 0) x) (enough x)

def plus (a : Term) := Term.bin .add a (.int 1)

def big (a : Term) := Term.bin .ge a (.int 10)

def divided (a : Term) := Term.bin .div a (.int 10)

def last (a : Term) := takes (.bin .lt a (.int 10)) (Shapes.equals (sizeOf a) (.int 1))

def many (a : Term) := takes (big a) (Shapes.equals (sizeOf a) (plus (sizeOf (divided a))))

def remainder (n k v : Term) : Term :=
  .bin .and (.bin .and (.bin .le (.int 1) k)
    (Shapes.equals (.bin .add (.bin .sub k (.int 1)) (sizeOf v)) (sizeOf n))) (.bin .le v n)

def answer (n k : Term) : Term :=
  .bin .and (.bin .and (Shapes.equals k (sizeOf n)) (.bin .le (.int 1) k)) (.bin .le k (.int 37))

macro "decimalFacts" : tactic =>
  `(tactic| (
    intro p ρ inputs facts
    dsimp +zetaDelta at inputs facts ⊢
    simp [remainder,between,enough,legal,plus,big,divided,last,many,answer,Shapes.unsigned,
      Shapes.equals,nonneg,Shapes.branch,takes,Term.yes,Term.no,numeric,sizeValue] at inputs facts ⊢))

macro "calculate" : tactic =>
  `(tactic| (decimalFacts; grind only [Image.numInt,intEq,Shapes.judgedYes,judgedNo]))

def contracts (v : Nat → Term) : List Rule :=
  let n := v 0
  let a := v 4
  let full := Shapes.unsigned 170141183460469231731687303715884105728
  [⟨⟨[full n,enough n],legal n,[]⟩,by calculate⟩,
   ⟨⟨[enough n],between (sizeOf n),[]⟩,by
     decimalFacts
     exact ⟨positive _,boundedWidth ‹_ ≤ limit›⟩⟩,
   ⟨⟨[full a],nonneg a,[]⟩,by calculate⟩,
   ⟨⟨[],last a,[]⟩,by
     decimalFacts
     intro low
     rw [small low]⟩,
   ⟨⟨[],many a,[]⟩,by
     decimalFacts
     intro high
     rw [step high]⟩,
   ⟨⟨[],.bin .ne (.int 10) (.int 0),[]⟩,by
     intro p ρ _ _
     simp [Image.int]⟩,
   ⟨⟨[full a],nonneg (divided a),[]⟩,by calculate⟩,
   ⟨⟨[],.bin .ge (sizeOf (divided a)) (.int 1),[]⟩,by
     decimalFacts
     exact positive _⟩]

def loop (v : Nat → Term) : List Rule :=
  let n := v 0
  let k := v 3
  let a := v 4
  let b := v 5
  let guard := Shapes.branch b (big a)
  let yes := Shapes.equals b .yes
  let no := Shapes.equals b .no
  let inv := remainder n k a
  let cap := between (sizeOf n)
  let dec := Shapes.equals (v 6) (divided a)
  let write := Shapes.equals (v 7) (v 6)
  [⟨⟨[Shapes.equals (v 1) (.int 1),Shapes.equals (v 2) n],remainder n (v 1) (v 2),[]⟩,by calculate⟩,
   ⟨⟨[inv,guard,yes,many a,dec,write,Shapes.equals (v 8) (plus k),Shapes.equals (v 9) (v 8)],
     remainder n (v 9) (v 7),[]⟩,by calculate⟩,
   ⟨⟨[guard,yes,dec,write],.bin .and (.bin .le (.int 0) a) (.bin .lt (v 7) a),[]⟩,by calculate⟩,
   ⟨⟨[inv,guard,yes,many a,.bin .ge (sizeOf (divided a)) (.int 1),cap],
     Shapes.unsigned 9223372036854775808 (plus k),[]⟩,by calculate⟩,
   ⟨⟨[inv,guard,no,last a,cap],answer n k,[k]⟩,by calculate⟩]

def accepts (g : Obligation) :=
  (contracts (Shapes.slot g) ++ loop (Shapes.slot g)).any fun q => q.val.applies g

theorem valid {p : Program} {g : Obligation} (ok : accepts g = true) : g.Valid p := by
  obtain ⟨q,_,yes⟩ := List.any_eq_true.mp ok
  exact Shapes.Pattern.sound q.property yes

#print axioms valid
end Makoto.S1.Raw.Full.Goal.Erased.Decimal
