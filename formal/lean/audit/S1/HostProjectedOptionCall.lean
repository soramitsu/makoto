import HostProjectedOptionGuard

/-! Recover the very same caller-side argument and body guarantees
    for a guarded divisor as for the other supported calls. This case
    only occurs at a terminal operand, so its outgoing scope is unused. -/
namespace Makoto.S1.HostReserve.Projected.OptionCases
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

def division (p : Schema.Program) (f : Func) (i : Nat) (xs : List Spec) (ty : Schema.Ty) :=
  xs.all Ensure.enabled && p.specFns[i]?.any fun g =>
    decide (Applied.compatible g xs ty) &&
      (arguments f xs && decide (Demands.route g = some .divisor) && Demands.supports p g)

def final (p : Schema.Program) (f : Func) (E : Goal.Env) (e : Spec) :=
  Applied.operand p f E true e ||
    match e with
    | ⟨.Call i xs,ty,_⟩ => division p f i xs ty
    | _ => false

variable [m : Goal.Meaning]

theorem called (law : Goal.Follows p m) (source : Inputs f u) (shown : Goal.Shows p ρ E u)
    (checked : division p f i xs ty = true)
    (made : Goal.duties p E S ⟨.Call i xs,ty,sp⟩ = some (ds,T))
    (ready : Duty.Ready p ρ S) (sat : Duty.Satisfied p ρ ds) :
    Applied.Called p u i xs ty sp := by
  simp only [Goal.duties,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at made
  obtain ⟨_,_,all,g,idx,a,render,_,guards,_,_,rfl,rfl⟩ := made
  simp only [division,idx,Option.any_some] at checked
  obtain ⟨args,checked⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨ok,legal⟩ := Bool.and_eq_true_iff.mp checked
  have compatible := of_decide_eq_true ok
  obtain ⟨one,two⟩ := Duty.splitDuties sat
  obtain ⟨rfl,safe⟩ := Applied.arguments shown args all ready one
  have yes := Applied.claims (Applied.bind shown render compatible.1) guards ready two
  refine ⟨safe,⟨g,idx,yes,defined source legal yes⟩,g,idx,compatible,?_⟩
  have eq := law _ _ (Goal.means p u xs) idx
  rw [Goal.mean]
  split
  · rw [propext eq.2]
  exact eq.1

theorem last (law : Goal.Follows p m) (source : Inputs f u) (shown : Goal.Shows p ρ E u)
    (hit : final p f E e = true)
    (made : Goal.duties p E S e = some (ds,T)) (base : Duty.Ready p ρ S)
    (ok : Duty.Satisfied p ρ ds) : Applied.Evaluated p u e := by
  rcases Bool.or_eq_true_iff.mp hit with normal|more
  · exact (Applied.evaluated law source.1 shown normal made base ok).2
  split at more <;> try contradiction
  exact .direct (called law source shown more made base ok)

#print axioms called
#print axioms last
end Makoto.S1.HostReserve.Projected.OptionCases
