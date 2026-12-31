import HostProjectedAppliedClaims

/-! Use the checked definition bodies. The independent generator
    supplies guard truth, even for guards on otherwise total bodies.
    A recursive visit also needs a byte domain, which comes from the
    executable signature and the caller's entry condition. -/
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

def original : List Spec → Bool
  | [⟨.View ⟨.Old ⟨.Local 0,_,_⟩,_,_⟩,_,_⟩,⟨.Lift ⟨.Local 1,_,_⟩,_,_⟩] => true
  | _ => false

def body (p : Schema.Program) (f : Func) (g : SpecFn) (xs : List Spec) :=
  Demands.freeBody p g.body ||
    (Goal.WindowsMeaning.visit f && !Goal.exclusive f 1 && original xs && decide (g.params = [0,1]) &&
      Demands.target p 0 .free && Demands.target p 1 .visit && Demands.visit g.body)

def Inputs (f : Func) (u : Goal.View) :=
  Goal.WindowsMeaning.visit f = true → Goal.exclusive f 1 = false →
    ∃ ns k, u.old 0 = row ns ∧ u.cur 1 = .int k ∧ Inside ns k

variable [m : Goal.Meaning]

theorem inputs {args : List Full.Value} {t : Store} {v : Full.Value}
    (good : Static.Admissible p f args) (pre : Goal.Requires p f args) :
    Inputs f (Ensure.view f args t v) := by
  intro where' read
  obtain ⟨ns,k,buf,ix,domain⟩ := visitDomain where' good pre
  refine ⟨ns,k,buf,?_,domain⟩
  simpa [Ensure.view,Goal.finals,read] using ix

theorem defined (source : Inputs f u) (hit : body p f g xs = true) :
    Demands.Defined p m (.given g (Goal.means p u xs)) g.body := by
  simp only [body,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hit
  rcases hit with plain|⟨⟨⟨⟨⟨⟨caller,read⟩,args⟩,params⟩,zero⟩,one⟩,recursive⟩
  · exact Demands.free plain
  obtain ⟨ns,k,buf,ix,domain⟩ := source caller read
  unfold original at args
  split at args <;> try contradiction
  simp only [Goal.means,Goal.mean,buf,ix]
  exact Demands.visitingStep zero one params domain recursive

#print axioms inputs
#print axioms defined
end Makoto.S1.HostReserve.Projected.Applied
