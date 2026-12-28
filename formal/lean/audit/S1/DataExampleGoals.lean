import DataGoalGen

/-! Contract examples describe a permitted or forbidden outcome. These
    obligations are independent of the bodies that implement the contract. -/
namespace Makoto.S1.Raw.Full.Goal.ExampleGoals
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2000000

structure Actuals where
  before : List (Option Term)
  after : List (Option Term)
  inputs : List Term := []
  refs : List Term := []

private def empty : Env := ⟨[],[],none,[]⟩

/-- The closed data fragment refuses any expression that would also
    require an unreported definedness condition. -/
def literal (p : Program) (e : Spec) : Option Term := do
  let ds ← defined p empty ⟨0,[],[]⟩ e
  guard ds.isEmpty
  render p empty false e

def bind (p : Program) (f : Func) : List Param → List ExampleArg → Actuals → Option Actuals
  | [],[],xs => some xs
  | q::qs,a::args,xs => do
    let i := q.localId
    let d ← f.locals[i]?
    let some none := xs.before[i]? | none
    let b ← literal p a.before
    let test ← condition p d.ty b
    let (v,extras) ← match q.mode,a.after with
      | .RefMut,some out => do
        let v ← literal p out
        let ok ← condition p d.ty v
        let lengths := match d.ty with
          | .Array .. | .Slice .. => [(Term.len v).eq (.len b)]
          | _ => []
        pure (v,ok :: lengths)
      | .RefMut,none => none
      | _,none => some (b,[])
      | _,_ => none
    bind p f qs args ⟨xs.before.set i (some b),xs.after.set i (some v),
      xs.inputs ++ [test],xs.refs ++ extras⟩
  | _,_,_ => none

structure Plan where
  wellFormed : List Term
  requires : List Term
  ensures : List Term
  positive : Bool

def plan (p : Program) (e : Schema.Example) : Option Plan := do
  let f ← p.fns[e.callee]?
  let vs := List.replicate f.locals.length none
  let args ← bind p f f.params e.args ⟨vs,vs,[],[]⟩
  let (result,tests) ← match e.outcome with
    | some out => do
      let v ← literal p out
      let ok ← condition p f.ret v
      pure (some v,[ok])
    | none => some (none,[])
  let pre ← f.requires.mapM fun r => render p ⟨args.before,args.before,none,[]⟩ true r.prop
  let post ← f.ensures.mapM fun r => render p ⟨args.after,args.before,result,[]⟩ true r.prop
  return ⟨args.inputs ++ tests ++ args.refs,pre,post,e.positive⟩

def Plan.questions (q : Plan) : List Term :=
  let conclusion := Term.allOf q.ensures
  Term.both q.wellFormed :: (q.requires ++ [if q.positive then conclusion else conclusion.not])

/-- An excluded outcome violates at least one postcondition. The caller
    must still prove the arguments, results and preconditions admissible. -/
theorem meaning [Meaning] {p : Program} {ρ : Valuation} (q : Plan) :
    (∀ t ∈ q.questions, t.holds p ρ) ↔
      (∀ t ∈ q.wellFormed, t.holds p ρ) ∧ (∀ t ∈ q.requires, t.holds p ρ) ∧
      ((∀ t ∈ q.ensures, t.holds p ρ) ↔ q.positive = true) := by
  cases q with
  | mk wf pre post sign =>
    cases sign <;> simp [Plan.questions,List.mem_append,or_imp,forall_and,bothHolds,allHolds,Term.holdsNot]

def questions (p : Program) (e : Schema.Example) : Option (List Term) :=
  (plan p e).map Plan.questions

#print axioms meaning
end Makoto.S1.Raw.Full.Goal.ExampleGoals
