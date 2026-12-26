import DataGoalGen

/-! Declaration obligations of specification functions on validated Core.
    The definedness traversal is the one used by executable contracts. Direct
    recursion has a second traversal with its own evaluation guards. -/
namespace Makoto.S1.Raw.Full.Goal.SpecQuestions
open Schema
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Ukehi prints a result-type obligation as a refinement. Its underlying
    formula is a postcondition at the declaration. -/
structure Question where
  obligation : Obligation
  refinement : Bool := false

/-- Parameter metadata for the existing binder printer. -/
def asFunc (s : SpecFn) : Func :=
  ⟨s.name,s.isPublic,false,false,false,[],s.params.map (fun l => ⟨l,.Value⟩),s.ret,s.locals,
   s.requires,[],none,s.decreases,[],none,none,false,s.span⟩

/-- A sequence uses the list carrier of a slice. Its facts come from
    `told` at the original type, so no bound on its length is assumed. -/
def binder (v : Var) : Var :=
  match v.ty with
  | .Seq t => {v with ty := .Slice t}
  | _ => v

def start (p : Program) (s : SpecFn) : Option Sym := do
  guard (s.params = List.range s.locals.length)
  let xs := params s.locals 0
  let facts ← xs.mapM fun x => told p x.ty (.var (binder x).name)
  return ⟨xs.map binder,facts.flatten,xs.map fun x => some (.var (binder x).name)⟩

/-- The literal sequence fragment is an empty sequence followed by
    zero or more pushes. Preserve left-to-right evaluation of all elements. -/
def literal (ty : Ty) : Spec → Option (List Spec)
  | ⟨.SeqEmpty,t,_⟩ => if t = .Seq ty then some [] else none
  | ⟨.SeqPush a b,t,_⟩ => do
    guard (t = .Seq ty ∧ b.ty = ty)
    return (← literal ty a) ++ [b]
  | _ => none

/-- Only push literals of mathematical integers are normalized. Their
    result has trivial well-formedness, so no obligation refers to a
    differently printed constructor for the sequence. -/
def body (s : SpecFn) : Option Spec := do
  guard (s.body.ty = s.ret)
  match s.body.kind,s.ret with
  | .SeqPush ..,.Seq .MathInt =>
    return ⟨.SeqLit (← literal .MathInt s.body),s.ret,s.body.span⟩
  | .SeqPush ..,_ => none
  | _,_ => some s.body

def decrease (σ : Sym) (S : Scope) (new old : List Term) : Question :=
  ⟨⟨none,.termination,σ.binders ++ S.opened,S.facts,descent new old⟩,false⟩

variable (p : Program) (i : Nat) (s : SpecFn) (σ : Sym) (old : List Term)

/-- The self-call gets its arguments in the current environment. Its
    measure sees those arguments as locals, with no ambient binders. -/
def occurrence (E : Env) (S : Scope) (args : List Spec) : Option Question := do
  guard (s.recursive = true ∧ args.length = s.params.length ∧ old ≠ [])
  let cur ← args.mapM fun a => (render p E false a).map some
  let new ← s.decreases.mapM (render p ⟨cur,cur,none,[]⟩ false)
  guard (new.length = old.length)
  return decrease σ S new old

mutual
/-- Visit a call before its argument subexpressions. A short-circuit
    operation or conditional guards only the branch it selects. -/
def calls : Nat → Env → Scope → Spec → Option (List Question)
  | 0,_,_,_ => none
  | n+1,E,S,e =>
    let visit := calls n E S
    let many := fun (xs : List Spec) => (xs.mapM visit).map List.flatten
    match e.kind with
    | .Local _ | .Bound _ | .Int _ | .Bool _ | .Unit | .IntMin _ | .IntMax _ | .SeqEmpty | .None => some []
    | .Lift a | .Not a | .Neg a | .SeqLen a | .View a | .Field a _ | .Repeat a _ | .Some a | .Tag a => visit a
    | .Machine _ _ xs | .SeqLit xs | .Array xs | .Struct _ xs | .Variant _ _ xs => many xs
    | .SeqIndex a b => many [a,b]
    | .SeqSubrange a b c | .SeqUpdate a b c => many [a,b,c]
    | .Call j args => do
      let here ← if i = j then do pure [← occurrence p s σ old E S args] else pure []
      return here ++ (← many args)
    | .Binary op a b => do
      let left ← visit a
      let T ← match op with
        | .And | .Implies => do pure (S.assume [← render p E true a])
        | .Or => do pure (S.assume [.not (← render p E true a)])
        | _ => pure S
      return left ++ (← calls n E T b)
    | .If c a b => do
      let t ← render p E true c
      return (← visit c) ++ (← calls n E (S.assume [t]) a) ++ (← calls n E (S.assume [.not t]) b)
    | .Let x a b => do
      let first ← visit a
      return first ++ (← calls n (E.bind x.id (← render p E false a)) S b)
    | .Forall bs a | .Exists bs a => binders n E S bs a
    | .Match a arms => do
      let value ← render p E false a
      return (← visit a) ++ (← casesOf n E S a.ty value [] arms)
    | _ => none
def casesOf : Nat → Env → Scope → Ty → Term → List Term → List SpecArm → Option (List Question)
  | 0,_,_,_,_,_,_ => none
  | _+1,_,_,_,_,_,[] => some []
  | n+1,E,S,ty,value,before,a::arms => do
    let test ← armTag p ty value before a.pattern
    let (F,T) ← openArm p ty value a.pattern E (S.assume [test])
    return (← calls n F T a.body) ++ (← casesOf n E S ty value (before ++ [test]) arms)
def binders : Nat → Env → Scope → List Binder → Spec → Option (List Question)
  | 0,_,_,_,_ => none
  | n+1,E,S,[],body => calls n E S body
  | n+1,E,S,b::bs,body => do
    match b.range with
    | some (lo,hi) =>
      let v := S.next .MathInt
      let range := ((← render p E false lo).le v).and (v.lt (← render p E false hi))
      return (← calls n E S lo) ++ (← calls n E S hi) ++
        (← binders n (E.bind b.id v) (S.open b.id b.name .MathInt [range]) bs body)
    | none =>
      let v := S.next b.ty
      binders n (E.bind b.id v) (S.open b.id b.name b.ty (← wf p b.ty v)) bs body
end

def result (σ : Sym) (q : Term) : Question :=
  ⟨⟨none,.postcondition,σ.binders,σ.facts,q⟩,true⟩

/-- Declaration order is requires, measure, body, direct descent, then
    result. Unsupported syntax, exhausted traversal depth, missing binders
    and calls inconsistent with the recursive flag all cause refusal. -/
def goals (p : Program) (i : Nat) : Option (List Question) := do
  let s ← p.specFns[i]?
  let entry ← start p s
  let (one,pre) ← suppose p entry.cur none s.requires entry
  let (two,old) ← Goal.measure p entry.cur none pre s.decreases
  let E : Env := ⟨entry.cur,entry.cur,none,[]⟩
  let e ← body s
  let three := pre.duties none (← defined p E pre.scope e)
  let steps ← calls p i s pre old 256 E pre.scope e
  guard (s.recursive = !steps.isEmpty)
  let v ← render p E false e
  let ws ← told p s.ret v
  let all := (one ++ two ++ three).map (fun o => Question.mk o false) ++ steps ++ ws.map (result pre)
  guard (all.all fun x => x.obligation.closed p)
  return all

section
variable [Meaning] {p : Program} {i : Nat} {s : SpecFn} {σ : Sym}

/-- Appending a literal element preserves the order of its interpretation. -/
theorem meansSnoc (p : Program) (v : View) (xs : List Spec) (a : Spec) :
    means p v (xs ++ [a]) = means p v xs ++ [mean p v a] := by
  induction xs with
  | nil => simp [means]
  | cons _ _ ih => simp [means,ih]

/-- Flattening the supported chain of pushes to a literal preserves the
    meaning of the whole sequence under every interpretation of calls. -/
theorem literalMeans {ty : Ty} {e : Spec} {xs : List Spec} (ok : literal ty e = some xs) (v : View) :
    mean p v e = .node .list (means p v xs) := by
  induction e using literal.induct ty generalizing xs with
  | case1 =>
    simp [literal] at ok
    subst xs
    simp [mean,means]
  | case2 t _ ne => simp [literal,ne] at ok
  | case3 a b t sp ih =>
    simp only [literal,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,_,ys,earlier,rfl⟩ := ok
    simp [mean,ih earlier,Image.childrenNode,meansSnoc]
  | case4 e one two =>
    obtain ⟨k,t,sp⟩ := e
    cases k <;> first | exact False.elim (one _ _ rfl) | exact False.elim (two _ _ _ _ rfl) | contradiction

/-- For a scalar measure the actual natural-valued rank of a self-call
    decreases. The new integer measure may be negative, so the
    translation to a rank adds one before taking the natural part. -/
theorem smaller {E : Env} {S : Scope} {args : List Spec} {q : Question} {b : Term} {ρ : Valuation}
    (made : occurrence p s σ [b] E S args = some q) (valid : q.obligation.Valid p)
    (fit : ∀ x ∈ σ.binders ++ S.opened, Fit p false x.ty (ρ x.name))
    (facts : ∀ h ∈ S.facts, h.holds p ρ) :
    ∃ cur a, args.mapM (fun x => (render p E false x).map some) = some cur ∧
      s.decreases.mapM (render p ⟨cur,cur,none,[]⟩ false) = some [a] ∧
      ((a.val p ρ).num + 1).toNat < ((b.val p ρ).num + 1).toNat := by
  simp only [occurrence,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at made
  obtain ⟨_,_,cur,actual,new,measured,_,len,rfl⟩ := made
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp len
  refine ⟨cur,a,actual,measured,?_⟩
  have h := valid ρ fit facts
  change (0 ≤ (b.val p ρ).num ∧ (a.val p ρ).num < (b.val p ρ).num) at h
  omega

/-- Under the entry facts, validity of the generated questions bounds the
    value of an integer-returning specification's body. The meaning of
    called specifications is still a parameter of this theorem. -/
theorem resultRange {qs : List Question} {ty : IntTy} {entry pre : Sym} {ds : List Obligation}
    {ρ : Valuation} {v : View} (fn : p.specFns[i]? = some s) (ret : s.ret = .Int ty)
    (made : goals p i = some qs) (valid : ∀ q ∈ qs, q.obligation.Valid p)
    (initial : start p s = some entry) (requires : suppose p entry.cur none s.requires entry = some (ds,pre))
    (shown : Shows p ρ ⟨entry.cur,entry.cur,none,[]⟩ v)
    (fit : ∀ x ∈ pre.binders, Fit p false x.ty (ρ x.name))
    (facts : ∀ h ∈ pre.facts, h.holds p ρ) : Data.inRange ty (mean p v s.body).num = true := by
  simp only [goals,fn,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.exists] at made
  obtain ⟨s',eq,_,started,_,_,pre',_,_,_,e,norm,_,_,_,_,_,_,a,rendered,ws,question,_,_,rfl⟩ := made
  subst s'
  rw [initial] at started
  cases started
  rw [requires] at pre'
  cases pre'
  have same : e = s.body := by
    simp only [body,ret,Option.bind_eq_bind,Option.bind_eq_some_iff] at norm
    obtain ⟨_,_,norm⟩ := norm
    split at norm <;> first | contradiction | exact (Option.some.inj norm).symm
  subst e
  have same : a.val p ρ = mean p v s.body := renders s.body shown rendered
  rw [ret] at question
  have singleton : ws = [a.range ty] := by
    simpa [told,wf,condition,conds,Term.range,Term.and] using question.symm
  subst ws
  rw [← same,← rangeHolds]
  exact valid (result pre (a.range ty)) (by simp) ρ fit facts

end

#print axioms literalMeans
#print axioms smaller
#print axioms resultRange
end Makoto.S1.Raw.Full.Goal.SpecQuestions
