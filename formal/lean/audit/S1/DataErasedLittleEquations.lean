import DataErasedLittleModel

/-! Check the two specification equations in the decoded program. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Little
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

attribute [local instance] words

private def x (i : Nat) := Term.var (.free i .MathInt)

private def vars : Env :=
  let four := [some (x 0),some (x 1),some (x 2),some (x 3)]
  ⟨four,four,none,[]⟩

private def values (a b c d : Image) : Valuation
  | .free 0 _ => a
  | .free 1 _ => b
  | .free 2 _ => c
  | .free 3 _ => d
  | _ => .unit

def writes : Term :=
  let j := Term.var (.bound 1)
  let out := Term.bin .or (j.lt (x 2)) (.bin .ge j (x 3))
  let same := (get (x 1) j).eq (get (x 0) j)
  ((Term.len (x 1)).eq (.len (x 0))).and
    (.all 1 .MathInt ((j.inside (x 1)).imp (out.imp same)))

def readBody := equation (x 0) (x 1) (x 2) (x 3)
def wroteBody := Term.test true writes

def conforms (p : Program) (i : Nat) (t : Term) (args : List Ty) (ret : Ty) (rec' : Bool) :=
  p.specFns[i]?.any fun g =>
    decide (g.params = [0,1,2,3] ∧ g.locals.map (·.ty) = args ∧ g.ret = ret ∧
      g.recursive = rec' ∧ g.requires = [] ∧ render p vars false g.body = some t)

def definitions (p : Program) : Bool :=
  let bytes := Ty.Seq (.Int .U8)
  conforms p 3 readBody [bytes,.MathInt,.MathInt,.MathInt] .MathInt true &&
    conforms p 12 wroteBody [bytes,bytes,.MathInt,.MathInt] .Bool false

variable {p : Program} {g : SpecFn} {ρ : Valuation} {a b c d : Image}
    {i : Nat} {ty : Ty} {args : List Ty} {rec' : Bool} {t : Term}

private theorem shown (param : g.params = [0,1,2,3]) :
    Shows p (values a b c d) vars (.given g [a,b,c,d]) := by
  have atSlot : ∀ l u, vars.cur[l]? = some (some u) →
      u.val p (values a b c d) = (View.given g [a,b,c,d]).cur l := by
    intro l u eq
    match l with
    | 0 | 1 | 2 | 3 | _+4 => simp [vars] at eq <;> subst u <;> simp [View.given,param,x,values] <;> rfl
  exact ⟨atSlot,atSlot,by simp [vars],by simp [vars]⟩

theorem writesHolds : writes.holds p (values a b c d) ↔
    Wrote a.children b.children c.num d.num := by
  simp only [writes,Term.holdsAnd,Term.holdsEq,Term.valLen,Term.holdsAll,Term.imp,Term.holdsImp,
    Term.inside,Term.holdsLe,Term.holdsLt,Term.holdsOr,Term.holdsGe,byte,Term.valVar,Term.valInt,
    Valuation.same,Image.numInt]
  constructor
  · rintro ⟨eq,all⟩
    refine ⟨?_,fun i lo hi outside => all (.int i) .math ⟨lo,hi⟩ outside⟩
    simp [values,x,Image.int] at eq
    omega
  · rintro ⟨eq,all⟩
    refine ⟨?_,?_⟩
    · simp [values,x,eq]
    intro v fit
    cases fit with
    | @math n => exact fun h => all n h.1 h.2

def Equation (p : Program) (i : Nat) : Prop :=
  ∃ g, p.specFns[i]? = some g ∧ ∀ a b c d : Image,
    Meaning.value i [a,b,c,d] = mean p (.given g [a,b,c,d]) g.body ∧
    (Meaning.truth i [a,b,c,d] ↔ (mean p (.given g [a,b,c,d]) g.body).yes)

theorem rendered (ok : conforms p i t args ty rec' = true) :
    ∃ g, p.specFns[i]? = some g ∧ ∀ a b c d, t.val p (values a b c d) = mean p (.given g [a,b,c,d]) g.body := by
  obtain ⟨f,idx,checks⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨params,_,_,_,_,ok⟩ := of_decide_eq_true checks
  exact ⟨f,idx,fun _ _ _ _ => renders f.body (shown params) ok⟩

theorem equations (ok : definitions p = true) : Equation p 3 ∧ Equation p 12 := by
  obtain ⟨left,right⟩ := Bool.and_eq_true _ _ |>.mp ok
  constructor
  · obtain ⟨f,idx,ok⟩ := rendered left
    refine ⟨f,idx,fun a b c d => ?_⟩
    rw [← ok a b c d,readBody,equationVal]
    exact ⟨rfl,Iff.rfl⟩
  · obtain ⟨f,idx,ok⟩ := rendered right
    refine ⟨f,idx,fun a b c d => ?_⟩
    rw [← ok a b c d,wroteBody,Term.valTest,writesHolds]
    exact ⟨rfl,judgedYes.symm⟩

#print axioms writesHolds
#print axioms equations
end Makoto.S1.Raw.Full.Goal.Erased.Little
