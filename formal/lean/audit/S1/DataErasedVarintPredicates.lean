import DataErasedVarintValues

/-! The canonicality, continuation-bit, minimality and frame predicates
    relate the reader to exactly the two intervals from the writers. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint
open Schema Little
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192
attribute [local instance] wire

def okBody : Term :=
  let k := stopAt10 (x 0) (x 1) (x 2)
  let sum := read0 (x 0) (x 1) (plus k 1)
  let ok := (Term.bin .ge k (.int 0)).and (sum.le (.int 18446744073709551615))
  let one := Term.bin .or (.not ((x 3).eq .yes)) (k.eq (x 1))
  .test true (ok.and (.bin .or one ((atTerm (x 0) k).ne (.int 0))))

def shapeBody : Term :=
  let pos := (Term.int 0).le (x 1)
  let bounds := (pos.and ((x 1).lt (x 2))).and ((x 2).le (.len (x 0)))
  .test true ((bounds.and (earlier (x 0) (x 1) (x 2))).and (lt128 (x 0) (x 2)))

def minimalBody : Term :=
  let one := (Term.bin .sub (x 2) (x 1)).eq (.int 1)
  .test true (.bin .or one ((atTerm (x 0) (last (x 2))).ne (.int 0)))

def wroteBody : Term :=
  let j := Term.var (.bound 1)
  let out := Term.bin .or (j.lt (x 2)) (.bin .ge j (x 3))
  let same := (Little.get (x 1) j).eq (Little.get (x 0) j)
  .test true (((Term.len (x 1)).eq (.len (x 0))).and
    (.all 1 .MathInt ((j.inside (x 1)).imp (out.imp same))))

variable {p : Program} {a b c d : Image}

theorem okEq : okBody.val p (env a b c d) = judged (Ok a.children b c.num d) := by
  simp only [okBody,Term.valTest,Term.holdsAnd,Term.holdsGe,Term.holdsLe,Term.holdsOr,
    Term.holdsNot,Term.holdsEq,Term.holdsNe,atTermVal,valRead,valStop,plus,
    Little.add,Term.valBin,Term.valInt,Image.numInt,numeric,x,Term.valVar,env,Ok]
  rfl

theorem shapeEq : shapeBody.val p (env a b c d) = judged (Shape a.children b.num c.num) := by
  simp only [shapeBody,earlier,range,ge128,lt128,last,Term.valTest,Term.holdsAnd,
    Term.holdsLe,Term.holdsLt,Term.holdsGe,Term.valLen,Term.holdsAll,Term.imp,Term.holdsImp,
    atIndex,Term.valInt,Term.valBin,numeric,Term.valVar,Valuation.same,Image.numInt,x,env]
  apply congrArg judged
  apply propext
  constructor
  · rintro ⟨⟨start,all⟩,last⟩
    exact ⟨⟨start,fun i h => all (.int i) .math h⟩,last⟩
  · rintro ⟨⟨start,all⟩,last⟩
    refine ⟨⟨start,?_⟩,last⟩
    intro d fit
    cases fit with
    | @math n => exact all n

theorem minimalEq : minimalBody.val p (env a b c d) = judged (Minimal a.children b.num c.num) := by
  simp only [minimalBody,Term.valTest,Term.holdsOr,Term.holdsEq,Term.holdsNe,atTermVal,
    last,Term.valInt,Term.valBin,numeric,Image.numInt,x,Term.valVar,env,Minimal]
  simp [Image.int]

theorem wroteEq : wroteBody.val p (env a b c d) = judged (Wrote a.children b.children c.num d.num) := by
  simp only [wroteBody,Term.valTest,Term.holdsAnd,Term.holdsEq,Term.valLen,Term.holdsAll,Term.imp,Term.holdsImp,
    Term.inside,Term.holdsLe,Term.holdsLt,Term.holdsOr,Term.holdsGe,atIndex,Term.valVar,Term.valInt,
    Valuation.same,Image.numInt,x,env]
  apply congrArg judged
  apply propext
  constructor
  · rintro ⟨eq,all⟩
    refine ⟨?_,fun i lo hi outside => all (.int i) .math ⟨lo,hi⟩ outside⟩
    simp [Image.int] at eq
    omega
  · rintro ⟨eq,all⟩
    refine ⟨?_,?_⟩
    · simp [eq]
    intro v fit
    cases fit with
    | @math n => exact fun h => all n h.1 h.2

def definitions (p : Program) :=
  valuesMatch p &&
  conforms p 5 okBody [bytes,math,math,.Bool] .Bool &&
  conforms p 7 shapeBody seq3 .Bool &&
  conforms p 8 minimalBody seq3 .Bool &&
  conforms p 12 wroteBody [bytes,bytes,math,math] .Bool

def used : List Nat := [0,1,2,4,5,7,8,9,10,11,12]

theorem equations (h : definitions p = true) : ∀ i ∈ used, Equation p i := by
  simp only [definitions,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨values,h5⟩,h7⟩,h8⟩,h12⟩ := h
  obtain ⟨h0,h1,h2,h4,h9,h10,h11⟩ := valueEquations values
  simp only [used,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨h0,h1,h2,h4,equation h5 (fun _ _ _ _ => okEq),
    equation h7 (fun _ _ _ _ => shapeEq),equation h8 (fun _ _ _ _ => minimalEq),
    h9,h10,h11,equation h12 (fun _ _ _ _ => wroteEq),fun _ => trivial⟩

#print axioms equations
end Makoto.S1.Raw.Full.Goal.Erased.Varint
