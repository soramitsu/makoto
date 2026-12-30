import HostTypedStrictNestedValues

/-! Calls to other declarations carry the actual images of their
    arguments, including the denominator requirement for division. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict.Nested
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192


variable {p : Schema.Program} {r : Table} {m : Meaning} {f : Func} {v : View}
    {e a b : Spec} {z : Binder} {i j : Nat} {x y : Int} {g : SpecFn}
    {ds : List Image} {xs : List Int} {c : Clause}
variable {t : Schema.Ty} {w : IntTy} {d : Image} {bs : List UInt8} {ids : List Nat}
variable {args : List Value} {out : Value} {store : Store}
  {es : List Spec} {code : Raw.Block} {caller : Nat}
variable {sp : Span} {refs : Roots.References}
variable {h : SpecFn} {s : Site} {next : List Image}


def different (r : Table) (g h : SpecFn) : List Spec → Bool
  | [⟨.Local 0,_,_⟩,⟨.Local 1,_,_⟩] =>
    decide (g.params = [0,1] ∧ route g = some .divisor ∧ route h = some .divisor ∧ types h = types g)
  | [⟨.Local 0,_,_⟩,⟨.SeqLen _,_,_⟩] =>
    decide (g.params = [0] ∧ types g = [.Seq (.Int .U8)] ∧
      types h = [.Seq (.Int .U8),.MathInt] ∧ route h = some .free)
  | [a,b] =>
    decide (r = Table.total ∧ g.params = [0,1] ∧ route g = some .visit ∧
      types h = [.Int .U8,.Int .U8] ∧ route h = some .free) && octet a && octet b
  | _ => false

theorem cross (typed : Typed.check bs ids = some (p,r)) (ready : Ready p i g ds)
    (idx : p.specFns[j]? = some h) (ok : different r g h es = true) :
    Ready p j h (@means (interpretation p r) p (.given g ds) es) := by
  have order := of_decide_eq_true (Bool.and_eq_true_iff.mp (Typed.atFn typed idx).1).1
  letI : Meaning := interpretation p r
  unfold different at ok
  split at ok <;> try contradiction
  · obtain ⟨params,rt,other,typesEq⟩ := of_decide_eq_true ok
    rw [divisionArgs params rt ready]
    refine ⟨idx,⟨order,?_⟩,h,.divisor,idx,other,roleArgs ready rt⟩
    rw [typesEq]
    exact ready.2.1.2
  · obtain ⟨params,typesG,typesH,other⟩ := of_decide_eq_true ok
    refine ⟨idx,⟨order,?_⟩,h,.free,idx,other,trivial⟩
    rw [typesH]
    exact echoArgs params typesG ready _ _ _ _
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨rfl,params,rt,typesH,other⟩,first⟩,second⟩ := ok
  refine ⟨idx,⟨order,?_⟩,h,.free,idx,other,trivial⟩
  rw [typesH]
  exact workspaceArgs params rt ready first second

#print axioms cross
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict.Nested
