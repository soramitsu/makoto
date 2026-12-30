import HostProjectedAppliedBody

/-! A direct call contributes argument duties and the original
    declaration guards. Check all of them before using the equation.
    Discard the output scope only when this operand is the last one. -/
namespace Makoto.S1.HostReserve.Projected.Applied
open Schema Raw Full
open Goal.WindowsMeaning
open Goal.WindowsMeaning.Specifications
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {ρ : Goal.Valuation} {u : Goal.View}
    {E : Goal.Env} {S T : Goal.Scope} {ds : List Goal.Duty} {xs : List Spec} {i : Nat}
    {g : SpecFn} {term : Goal.Term} {ts : List Goal.Term} {b : SpecBinOp}
    {e x y : Spec} {ty : Schema.Ty} {sp : Schema.Span} {m : Goal.Meaning}

abbrev compatible (g : SpecFn) (xs : List Spec) (ty : Schema.Ty) :=
  g.params.Nodup ∧ g.params.length = xs.length ∧
  (∀ j ∈ g.params, j < g.locals.length) ∧ g.ret = ty

def tell (p : Schema.Program) (i : Nat) (g : SpecFn) (a : Goal.Term) :=
  let t := Goal.Term.app i a
  Goal.told p g.ret (if Goal.isBool p g.ret then .test true t else t)

def call (p : Schema.Program) (f : Func) (E : Goal.Env) (last : Bool)
    (i : Nat) (xs : List Spec) (ty : Schema.Ty) :=
  xs.all Ensure.enabled && p.specFns[i]?.any fun g =>
    decide (compatible g xs ty) && body p f g xs &&
    (last || (Goal.renderAll p E xs).any fun a => (tell p i g a).any List.isEmpty)

variable [m : Goal.Meaning]

def Called (p : Schema.Program) (u : Goal.View) (i : Nat) (xs : List Spec)
    (ty : Schema.Ty) (sp : Schema.Span) :=
  let vs := Goal.means p u xs
  (∀ x ∈ xs, Ensure.Safe p u x) ∧ Demands.Application p m i vs ∧
  ∃ g, p.specFns[i]? = some g ∧ compatible g xs ty ∧
    Goal.mean p u ⟨.Call i xs,ty,sp⟩ =
      let result := Goal.mean p (.given g vs) g.body
      if Goal.isBool p ty then Goal.judged result.yes else result

theorem called {last : Bool} (law : Goal.Follows p m)
    (source : Inputs f u) (shown : Goal.Shows p ρ E u)
    (checked : call p f E last i xs ty = true)
    (made : Goal.duties p E S ⟨.Call i xs,ty,sp⟩ = some (ds,T))
    (ready : Duty.Ready p ρ S) (sat : Duty.Satisfied p ρ ds) :
    (last = false → T = S) ∧ Called p u i xs ty sp := by
  simp only [Goal.duties,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨_,_,all,g,idx,a,render,_,guards,facts,told,rfl,rfl⟩ := made
  change tell p i g a = some facts at told
  simp only [call,idx,render,told,Option.any_some,Bool.and_eq_true,
    decide_eq_true_eq,Bool.or_eq_true] at checked
  obtain ⟨args,⟨ok,legal⟩,end'⟩ := checked
  obtain ⟨one,two⟩ := Duty.splitDuties sat
  obtain ⟨rfl,safe⟩ := arguments shown args all ready one
  refine ⟨?_,safe,⟨g,idx,?_,defined source legal⟩,g,idx,ok,?_⟩
  · intro final
    rcases end' with yes|empty
    · rw [final] at yes; contradiction
    cases facts <;> simp [Goal.Scope.assume] at empty ⊢
  · exact claims (bind shown render ok.1) guards ready two
  have eq := law _ _ (Goal.means p u xs) idx
  rw [Goal.mean]
  split
  · rw [propext eq.2]
  exact eq.1

#print axioms called
end Makoto.S1.HostReserve.Projected.Applied
