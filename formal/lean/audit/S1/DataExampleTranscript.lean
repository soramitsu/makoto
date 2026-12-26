import DataExampleGoals

/-! Contract examples describe a permitted or forbidden outcome. These
    obligations are independent of the bodies that implement the contract. -/
namespace Makoto.S1.Raw.Full.Goal.ExampleGoals
open Schema
set_option autoImplicit false
set_option maxHeartbeats 2000000

inductive Kind where
  | specWf | refinement | example
  deriving DecidableEq

private structure Extended where
  before : List (Option Term)
  after : List (Option Term)
  inputs : List Term := []
  refs : List Term := []
  extra : List (Kind × Term) := []

private def empty : Env := ⟨[],[],none,[]⟩

private def recordBase (p : Program) (i : Nat) : Option RefineDef := do
  let some (.Refine r) := p.types[i]? | none
  let .Struct _ := r.base | none
  return r

/-- In a refinement predicate the self value is the sole input. For
    contract projections the base record is explicit or reached through
    an outward coercion. Only forget the type when the base agrees. -/
private def projections (p : Program) (self : Option Ty) : Spec → Option Spec
  | ⟨.SelfValue,t,s⟩ => do
    guard (self = some t)
    return ⟨.Result,t,s⟩
  | e@⟨.Local _,_,_⟩ | e@⟨.Result,_,_⟩ => do
    guard self.isNone
    return e
  | e@⟨.Int _,_,_⟩ => some e
  | ⟨.Coerce a,t,_⟩ => do
    let .Refined i := a.ty | none
    guard ((← recordBase p i).base = t)
    return { (← projections p self a) with ty := t }
  | ⟨.Field a j,t,s⟩ => do
    let b ← projections p self a
    let ty ← match b.ty with
      | .Refined i => do pure (← recordBase p i).base
      | ty => some ty
    return ⟨.Field {b with ty := ty} j,t,s⟩
  | ⟨.Old a,t,s⟩ => do
    guard self.isNone
    return ⟨.Old (← projections p self a),t,s⟩
  | ⟨.Lift a,t,s⟩ => do return ⟨.Lift (← projections p self a),t,s⟩
  | ⟨.Binary op a b,t,s⟩ => do
    return ⟨.Binary op (← projections p self a) (← projections p self b),t,s⟩
  | ⟨.If c a b,t,s⟩ => do
    return ⟨.If (← projections p self c) (← projections p self a) (← projections p self b),t,s⟩
  | _ => none

private def contract (p : Program) (env : Env) (e : Spec) : Option Term :=
  render p env true e <|> do render p env true (← projections p none e)

private structure ValueChecks where
  value : Term
  check : Term
  extra : List (Kind × Term)

/-- An introduction of a named record refinement must establish the
    predicate both at the coercion and in the type's condition. Other
    definedness questions must be closed, with no implicit hypotheses. -/
private def checked (p : Program) (ty : Ty) (e : Spec) : Option ValueChecks := do
  if let .Refined i := ty then
    let r ← recordBase p i
    let .Coerce a := e.kind | none
    guard (e.ty = ty ∧ a.ty = r.base)
    let v ← literal p a
    let test ← condition p r.base v
    let claim ← projections p (some r.base) r.pred
    let pred ← render p ⟨[],[],some v,[]⟩ true claim
    return ⟨v,.both [test,pred],[(.refinement,pred)]⟩
  let ds ← defined p empty ⟨0,[],[]⟩ e
  guard (ds.all fun d => d.opened.isEmpty && d.facts.isEmpty)
  let v ← render p empty false e
  return ⟨v,← condition p ty v,ds.map fun d => (.specWf,d.claim)⟩

private def bindMore (p : Program) (f : Func) : List Param → List ExampleArg → Extended → Option Extended
  | [],[],xs => some xs
  | q::qs,a::args,xs => do
    let i := q.localId
    let d ← f.locals[i]?
    let some none := xs.before[i]? | none
    let ⟨b,test,first⟩ ← checked p d.ty a.before
    let (v,extras,last) ← match q.mode,a.after with
      | .RefMut,some out => do
        let ⟨v,ok,ds⟩ ← checked p d.ty out
        let lengths := match d.ty with
          | .Array .. | .Slice .. => [(Term.len v).eq (.len b)]
          | _ => []
        pure (v,ok :: lengths,ds)
      | .RefMut,none => none
      | _,none => some (b,[],[])
      | _,_ => none
    bindMore p f qs args ⟨xs.before.set i (some b),xs.after.set i (some v),
      xs.inputs ++ [test],xs.refs ++ extras,xs.extra ++ first ++ last⟩
  | _,_,_ => none

private def extended (p : Program) (e : Schema.Example) : Option (List (Kind × Term) × Plan) := do
  let f ← p.fns[e.callee]?
  let vs := List.replicate f.locals.length none
  let args ← bindMore p f f.params e.args ⟨vs,vs,[],[],[]⟩
  let (result,tests,ds) ← match e.outcome with
    | some out => do
      let ⟨v,ok,ds⟩ ← checked p f.ret out
      pure (some v,[ok],ds)
    | none => some (none,[],[])
  let pre ← f.requires.mapM fun r => contract p ⟨args.before,args.before,none,[]⟩ r.prop
  let post ← f.ensures.mapM fun r => contract p ⟨args.after,args.before,result,[]⟩ r.prop
  return (args.extra ++ ds,⟨args.inputs ++ tests ++ args.refs,pre,post,e.positive⟩)

/-- Preserve every existing plan. Only use the wider fragment for cases
    where the original plan refused to build. -/
def prepare (p : Program) (e : Schema.Example) : Option (List (Kind × Term) × Plan) :=
  match plan p e with
  | some q => some ([],q)
  | none => extended p e

private theorem prepareSign {p : Program} {e : Schema.Example} {q : Plan} {ds : List (Kind × Term)}
    (ok : prepare p e = some (ds,q)) : q.positive = e.positive := by
  unfold prepare at ok
  split at ok
  · rename_i a accepted
    cases ok
    cases result : e.outcome <;>
      simp only [plan,result,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at accepted <;>
      grind
  · cases result : e.outcome <;>
      simp only [extended,result,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok <;>
      grind

/-- Additional questions precede the example checks, including those
    for the outcome of a negative example. They are never negated. -/
def transcript (p : Program) (e : Schema.Example) : Option (List (Kind × Term)) := do
  let (ds,q) ← prepare p e
  return ds ++ q.questions.map fun t => (.example,t)

theorem unchanged {p : Program} {e : Schema.Example} {qs : List Term}
    (ok : questions p e = some qs) : transcript p e = some (qs.map fun t => (.example,t)) := by
  cases made : plan p e with
  | none => simp [questions,made] at ok
  | some q =>
    simp only [questions,made,Option.map_some,Option.some.injEq] at ok
    subst qs
    simp [transcript,prepare,made]

theorem transcriptMeaning [Meaning] {p : Program} {e : Schema.Example} {ρ : Valuation}
    {rows : List (Kind × Term)} (ok : transcript p e = some rows) :
    ∃ ds q, prepare p e = some (ds,q) ∧
      ((∀ r ∈ rows, r.2.holds p ρ) ↔
        (∀ d ∈ ds, d.2.holds p ρ) ∧ (∀ t ∈ q.wellFormed, t.holds p ρ) ∧
        (∀ t ∈ q.requires, t.holds p ρ) ∧ ((∀ t ∈ q.ensures, t.holds p ρ) ↔ e.positive = true)) := by
  simp only [transcript,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.exists] at ok
  obtain ⟨ds,q,made,rfl⟩ := ok
  refine ⟨ds,q,made,?_⟩
  rw [← prepareSign made,← meaning]
  simp [List.mem_append,or_imp,forall_and]

#print axioms unchanged
#print axioms transcriptMeaning

end Makoto.S1.Raw.Full.Goal.ExampleGoals
