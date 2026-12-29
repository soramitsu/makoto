import DataErasedVarintRender

/-! The arithmetic definitions, including the equations for both
    recursive functions on malformed or out-of-bounds inputs. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 8192
attribute [local instance] wire

abbrev atTerm := binary 0
abbrev lowTerm := unary 1
abbrev hornerTerm := call 2
abbrev stopTerm := call 4

def byteBody : Term :=
  .ite ((x 1).inside (x 0)) (Little.get (x 0) (x 1)) (.int 0)

def lowBody : Term :=
  .ite (.bin .ge (x 0) (.int 128)) (.bin .sub (x 0) (.int 128)) (x 0)

def sumBody : Term :=
  let bad := Term.bin .or ((x 1).lt (.int 0)) (.bin .gt (x 2) (.len (x 0)))
  let next := hornerTerm (x 0) (plus (x 1) 1) (x 2) (x 3)
  let sum := Little.add (lowTerm (Little.get (x 0) (x 1))) (Little.mul (.int 128) next)
  .ite ((x 2).le (x 1)) (x 3) (.ite bad (x 3) sum)

def stopBody : Term :=
  let first := Term.bin .or (.bin .ge (x 1) (x 3)) ((x 1).lt (.int 0))
  let bad := Term.bin .or first (.bin .ge (x 1) (.len (x 0)))
  let next := stopTerm (x 0) (plus (x 1) 1) (x 2) (x 3)
  let done := (Little.get (x 0) (x 1)).lt (.int 128)
  .ite (.bin .ge (x 1) (x 2)) (.int (-1)) (.ite bad (.int (-1)) (.ite done (x 1) next))

def widthBody : Term :=
  let choose := fun n k t => Term.ite ((x 0).lt (.int n)) (.int k) t
  choose 128 1 (choose 16384 2 (choose 2097152 3 (choose 268435456 4
    (choose 34359738368 5 (choose 4398046511104 6 (choose 562949953421312 7
      (choose 72057594037927936 8 (choose 9223372036854775808 9 (.int 10)))))))))

def times8 := Little.mul (x 0) (.int 8)
def keyBody := Little.add times8 (x 1)
def keyWidthBody := size times8

variable {p : Program} {a b c d : Image} {t s i j k : Term} {ρ : Valuation}

theorem atTermVal : (atTerm s i).val p ρ = atByte (s.val p ρ).children (i.val p ρ).num := rfl
theorem lowTermVal : (lowTerm t).val p ρ = low (t.val p ρ) := rfl
theorem sumTermVal : (hornerTerm s i j k).val p ρ =
    horner (s.val p ρ) (i.val p ρ) (j.val p ρ) (k.val p ρ) := rfl
theorem stopTermVal : (stopTerm s i j k).val p ρ =
    stop (s.val p ρ).children (i.val p ρ) (j.val p ρ).num (k.val p ρ).num := rfl

theorem byteEq : (byteBody.val p (env a b c d)) = atByte a.children b.num := by
  simp only [byteBody,Term.inside,Term.valIte,Term.holdsAnd,Term.holdsLe,Term.holdsLt,
    Term.valLen,atIndex,Term.valInt,Image.numInt,x,Term.valVar,env,atByte]

theorem lowEq : (lowBody.val p (env a b c d)) = low a := by
  simp only [lowBody,Term.valIte,Term.holdsGe,Term.valInt,Image.numInt,
    Term.valBin,numeric,x,Term.valVar,env,low]

theorem sumEq : (sumBody.val p (env a b c d)) = horner a b c d := by
  simp only [sumBody,Term.valIte,Term.holdsLe,Term.holdsOr,Term.holdsLt,Term.holdsGt,
    Term.valLen,Term.valInt,Image.numInt,sumTermVal,lowTermVal,atIndex,plus,Little.add,
    Little.mul,Term.valBin,numeric,hornerNum,x,Term.valVar,env]
  rw [horner]
  split
  · rw [if_pos (by omega)]
  split
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega),eval.eq_1 a.children b.num,if_neg (by omega),if_neg (by omega)]

theorem stopEq : (stopBody.val p (env a b c d)) = stop a.children b c.num d.num := by
  simp only [stopBody,Term.valIte,Term.holdsGe,Term.holdsOr,Term.holdsLt,
    Term.valLen,Term.valInt,Image.numInt,stopTermVal,atIndex,plus,Little.add,
    Term.valBin,numeric,x,Term.valVar,env]
  rw [stop.eq_1 a.children b]
  simp only [or_assoc]

theorem widthEq : (widthBody.val p (env a b c d)) = .int (width a.num) := by
  simp only [widthBody,Term.valIte,Term.holdsLt,Term.valInt,Image.numInt,x,Term.valVar,env,width]
  repeat' first | rfl | split

def valuesMatch (p : Program) :=
  conforms p 0 byteBody [bytes,math] math &&
  conforms p 1 lowBody [.Int .U8] math &&
  conforms p 2 sumBody seq4 math true &&
  conforms p 4 stopBody seq4 math true &&
  conforms p 9 widthBody [.Int .U64] math &&
  conforms p 10 keyBody [.Int .U32,.Int .U8] (.Int .U64) &&
  conforms p 11 keyWidthBody [.Int .U32] math

theorem valueEquations (h : valuesMatch p = true) :
    Equation p 0 ∧ Equation p 1 ∧ Equation p 2 ∧ Equation p 4 ∧
    Equation p 9 ∧ Equation p 10 ∧ Equation p 11 := by
  simp only [valuesMatch,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h4⟩,h9⟩,h10⟩,h11⟩ := h
  exact ⟨equation h0 (fun _ _ _ _ => byteEq),equation h1 (fun _ _ _ _ => lowEq),
    equation h2 (fun _ _ _ _ => sumEq),equation h4 (fun _ _ _ _ => stopEq),
    equation h9 (fun _ _ _ _ => widthEq),equation h10 (fun _ _ _ _ => rfl),
    equation h11 (fun _ _ _ _ => rfl)⟩

#print axioms valueEquations
end Makoto.S1.Raw.Full.Goal.Erased.Varint
