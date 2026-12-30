import HostProjectedAppliedPackage

/-! A generated nonzero guard is a semantic requirement on the
    actual second argument. Recover it from the declaration rather
    than assuming the first operand of a conjunction guarantees it. -/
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

def arguments (f : Func) : List Spec → Bool
  | [⟨.Local j,_,_⟩,⟨.Local k,_,_⟩] => Demands.argument f j && Demands.argument f k
  | _ => false

def Inputs (f : Func) (u : Goal.View) :=
  Applied.Inputs f u ∧ ∀ j, Demands.argument f j = true → ∃ x, u.cur j = .int x

theorem bound {z : Int} (ok : Inputs f u) :
    Inputs f (u.bind i (.int z)) := ok

variable [m : Goal.Meaning]

theorem inputs {args : List Full.Value} {t : Store} {v : Full.Value}
    (good : Static.Admissible p f args) (pre : Goal.Requires p f args) :
    Inputs f (Ensure.view f args t v) :=
  ⟨Applied.inputs good pre,fun _ ok => Demands.intArg ok good⟩

theorem divisor {vs : List Goal.Image} {a b : Int}
    (rt : Demands.route g = some .divisor) (values : vs = [.int a,.int b])
    (holds : ∀ c ∈ g.requires, (Goal.mean p (.given g vs) c.prop).yes) :
    b ≠ 0 := by
  obtain ⟨params,item,req,shape⟩ := Demands.division rt
  subst vs
  have truth := holds item (by rw [req]; exact List.mem_cons_self)
  unfold Demands.nonzero at shape
  split at shape <;> try contradiction
  rename_i body
  have zero : "0".toInt? = some 0 := Int.toInt?_repr 0
  have flag : Goal.isBool p (.Int .I32) = false := rfl
  rw [body] at truth
  intro off
  subst b
  simp [Goal.mean,Goal.meanBinary,Goal.View.given,params,flag,zero,Goal.Image.yes,
    Goal.Image.int,List.lookup_cons] at truth

theorem defined (source : Inputs f u)
    (guarded : (arguments f xs && decide (Demands.route g = some .divisor) &&
      Demands.supports p g) = true)
    (ready : ∀ c ∈ g.requires, (Goal.mean p (.given g (Goal.means p u xs)) c.prop).yes) :
    Demands.Defined p m (.given g (Goal.means p u xs)) g.body := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at guarded
  obtain ⟨⟨test,rt⟩,ok⟩ := guarded
  refine Demands.supported ok rt ?_
  unfold arguments at test
  split at test <;> try contradiction
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨a,first⟩ := source.2 _ left
  obtain ⟨b,second⟩ := source.2 _ right
  simp only [Goal.means,Goal.mean,first,second] at ready ⊢
  exact ⟨a,b,divisor rt rfl ready,rfl⟩

#print axioms inputs
#print axioms bound
#print axioms divisor
#print axioms defined
end Makoto.S1.HostReserve.Projected.OptionCases
