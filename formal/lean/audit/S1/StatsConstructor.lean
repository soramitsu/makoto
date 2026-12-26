import StatsRefinementTerms

/-! Constructor goals for the ordered-pair fragment. An actual declaration
    supplies the carrier, invariant and result equalities. The call has
    no parameters and its body has a literal construction, an introduction
    and a return. This extension has its own entry point. -/
namespace Makoto.S1.Raw.Full.StatsConstructor
open Schema Goal StatsRefinement
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

structure Plan where
  layout : Layout
  refined : Nat
  introSite : Nat
  returnSite : Nat
  first : Int
  second : Int
  expectedFirst : Int
  expectedSecond : Int

/-- The refinement clause on the result projects through an outward
    coercion. All annotations must match the declaration. -/
def resultField (l : Layout) (i j : Nat) : Spec → Bool
  | ⟨.Lift ⟨.Field ⟨.Coerce ⟨.Result,.Refined n,_⟩,.Struct b,_⟩ k,.Int t,_⟩,.MathInt,_⟩ =>
    decide (n = i ∧ b = l.base ∧ k = j ∧ t = l.word)
  | _ => false

def resultOrder (l : Layout) (i : Nat) : Spec → Bool
  | ⟨.Binary .Le a b,.Bool,_⟩ => resultField l i 1 a && resultField l i 0 b
  | _ => false

def literal (t : IntTy) (s : String) : Option Int := do
  let x ← s.toInt?
  guard (Data.inRange t x)
  return x

def equation (l : Layout) (i j : Nat) : Spec → Option Int
  | ⟨.Binary .Eq ⟨.Field ⟨.Result,.Refined n,_⟩ k,.Int t,_⟩ ⟨.Int s,.Int u,_⟩,.Bool,_⟩ => do
    guard (n = i ∧ k = j ∧ t = l.word ∧ u = l.word)
    literal l.word s
  | _ => none

def contract (l : Layout) (i : Nat) : List Clause → Option (Int × Int)
  | [⟨pred,.Refinement,_⟩,⟨⟨.Binary .And a b,.Bool,_⟩,origin,_⟩] => do
    guard (origin = .SpecFile ∨ origin = .Inline)
    guard (resultOrder l i pred)
    return (← equation l i 0 a,← equation l i 1 b)
  | _ => none

/-- A separate denotation of the allowed result clauses on a returned
    machine value. It evaluates the projections on the actual object. -/
def fieldAt (v : Value) (j : Nat) : Option Int := do
  let .node (.number x _) [] ← get [j] v | none
  return x

def liftedResult (v : Value) : Spec → Option Int
  | ⟨.Lift ⟨.Field ⟨.Coerce ⟨.Result,_,_⟩,_,_⟩ j,_,_⟩,_,_⟩ => fieldAt v j
  | _ => none

def fieldEq (v : Value) : Spec → Option Bool
  | ⟨.Binary .Eq ⟨.Field ⟨.Result,_,_⟩ j,_,_⟩ ⟨.Int s,_,_⟩,_,_⟩ => do
    return (← fieldAt v j) == (← s.toInt?)
  | _ => none

def satisfied (v : Value) (c : Clause) : Option Bool :=
  match c.prop.kind with
  | .Binary .Le a b => do
    let x ← liftedResult v a
    let y ← liftedResult v b
    return decide (x ≤ y)
  | .Binary .And a b => do
    let x ← fieldEq v a
    let y ← fieldEq v b
    return x && y
  | _ => none

def locals (l : Layout) (i : Nat) : List LocalDecl → Bool
  | [⟨.Temp m,.Struct b,false,false,_⟩,⟨.Temp n,.Refined k,false,false,_⟩] =>
    decide (b = l.base ∧ i = k ∧ m ≠ n)
  | _ => false

def readBody (l : Layout) (i : Nat) (x y : Int) : List Stmt → Option Plan
  | [⟨.Let 0 (.Struct j [.Const (.Int r t),.Const (.Int s u)]),k,_⟩,
      ⟨.Let 1 (.Coerce (.Move 0)),m,_⟩,⟨.Return (some (.Move 1)),n,_⟩] => do
    guard (j = l.base ∧ t = l.word ∧ u = l.word ∧ k < m ∧ m < n)
    return ⟨l,i,m,n,← literal t r,← literal u s,x,y⟩
  | _ => none

def plan (p : Program) (f : Func) : Option Plan := do
  let .Refined i := f.ret | none
  let l ← recognize p i
  guard (f.params.isEmpty && f.requires.isEmpty && f.effects.isEmpty && f.decreases.isEmpty &&
    f.contractCases.isEmpty && f.traitContract.isNone && f.intrinsic.isNone && !f.mayDiverge)
  guard (locals l i f.locals && Static.function p f)
  let (x,y) ← contract l i f.ensures
  let body ← f.body
  readBody l i x y body

inductive Kind where
  | refinement | postcondition
  deriving DecidableEq

/-- The distinct refinement label belongs to the transcript. The proof
    only uses the underlying quantified statement of each obligation. -/
structure Question where
  kind : Kind
  goal : Obligation

namespace Plan
variable (c : Plan)

def binder (n : Nat) : Var := ⟨n,.Struct c.layout.base,.version n 0⟩
def rep (n : Nat) : Term := .var (c.binder n).name
def made : Term :=
  .node (.Struct c.layout.base) .record (.cons (.int c.first) (.cons (.int c.second) .nil))

def initial : List Term := [(c.rep 0).eq c.made,bounds c.layout (c.rep 0)]
def finalFacts : List Term := c.initial ++
  [(c.rep 1).eq (c.rep 0), StatsRefinement.condition c.layout (c.rep 1)]
def equalities : Term :=
  .and (.eq (.field c.layout.base 0 (c.rep 1)) (.int c.expectedFirst))
       (.eq (.field c.layout.base 1 (c.rep 1)) (.int c.expectedSecond))

def introduction : Obligation :=
  ⟨some c.introSite,.assertion,[c.binder 0],c.initial,invariant c.layout (c.rep 0)⟩
def atReturn (claim : Term) : Obligation :=
  ⟨some c.returnSite,.postcondition,[c.binder 0,c.binder 1],c.finalFacts,claim⟩

def questions : List Question :=
  [⟨.refinement,c.introduction⟩,⟨.refinement,c.atReturn (invariant c.layout (c.rep 1))⟩,
    ⟨.postcondition,c.atReturn c.equalities⟩]

def result : Value := StatsRefinement.value c.layout c.first c.second
def correct : Prop := c.second ≤ c.first ∧ c.first = c.expectedFirst ∧ c.second = c.expectedSecond

/-- The tags keep the two refinement obligations distinct from the
    ordinary postcondition. Classification does not alter the formula. -/
theorem inventory :
    c.questions.map (fun q => (q.goal.site,q.kind)) =
      [(some c.introSite,.refinement),(some c.returnSite,.refinement),
       (some c.returnSite,.postcondition)] := rfl

end Plan

def goals (p : Program) (f : Func) := (plan p f).map Plan.questions

end Makoto.S1.Raw.Full.StatsConstructor
