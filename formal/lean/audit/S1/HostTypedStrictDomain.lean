import HostTypedStrictCalls

/-! At every checked call use its actual computed argument vector.
    The only additional path condition concerns quotient and remainder:
    in their Some branch, the preceding definedness predicate is true.
    That predicate implies a nonzero divisor. Other calls require no
    separate branch premise. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict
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

open HostReserve.VC.Package
variable {s : Site}

def Active (p : Schema.Program) (r : Table) (v : View) (s : Site) :=
  ∀ g, p.specFns[s.id]? = some g → route g = some .divisor →
    @Meaning.truth (interpretation p r) 0 (@means (interpretation p r) p v s.args)

def Live (p : Schema.Program) (r : Table) (v : View) (s : Site) :=
  Vector p r v s ∧ (Active p r v s → Permit p s.id (@means (interpretation p r) p v s.args))

theorem integerPairInputs (typed : Fits p [.Int .I32,.Int .I32] ds) :
    ∃ x y, ds = [.int x,.int y] := by
  match ds with
  | [a,b] =>
    obtain ⟨left,right,_⟩ := typed
    cases left
    cases right
    exact ⟨_,_,rfl⟩
  | [] | [_] | _::_::_::_ => simp [Fits] at typed

theorem live (ok : check bs ids = some (p,r)) (good : Static.Admissible p f args)
    (pre : Refinements.Precondition (interpretation p r) p f args)
    (frame : Roots.Frame p f args v) (hit : accepted p r f s = true) :
    Live p r v s := by
  have facts := vector ok good frame hit
  refine ⟨facts,fun active => ?_⟩
  obtain ⟨decl,atFn,_,sigOK,_,_⟩ := facts
  obtain ⟨found,idx,checks⟩ := (Option.any_eq_true ..).mp hit
  have align := Option.some.inj (idx.symm.trans atFn)
  subst found
  have kind := (Bool.and_eq_true_iff.mp checks).2
  have typed := (Roots.inspected (inspected ok).1).1
  unfold domain at kind
  cases rt : route decl with
  | none => rw [rt] at kind; contradiction
  | some role =>
    cases role with
    | free => exact ⟨decl,.free,atFn,rt,trivial⟩
    | visit =>
      rw [rt] at kind
      exact (Roots.initial typed atFn good pre frame kind).2.2
    | divisor =>
      simp only [rt,Bool.and_eq_true,decide_eq_true_eq] at kind
      obtain ⟨⟨rfl,sorts⟩,program⟩ := kind
      have defs := (Demands.inspected (Typed.inspected typed).1).2.1
      letI : Meaning := interpretation p .acyclic
      have law : Follows p (interpretation p .acyclic) :=
        meaningFollows (Bool.and_eq_true_iff.mp defs).1
      have fit := sigOK.2
      rw [sorts] at fit
      obtain ⟨x,y,actual⟩ := integerPairInputs fit
      have test := active decl atFn rt
      rw [actual] at test
      have legal := ((DivRem.equations law program).defined x y).mp test
      exact ⟨decl,.divisor,atFn,rt,x,y,legal.1,actual⟩

theorem called (ok : Live p r v s) (selected : Active p r v s) :
    let m := interpretation p r
    let ds := @means m p v s.args
    ∃ g, p.specFns[s.id]? = some g ∧ g.ret = s.ty ∧
      Ready p s.id g ds ∧ Application p m s.id ds ∧ Carrier p s.ty (@mean m p v s.term) := by
  obtain ⟨g,idx,ret,_,_,whenReady⟩ := ok.1
  have used := whenReady (ok.2 selected)
  exact ⟨g,idx,ret,used.1,used.2.1,by rw [← ret];exact used.2.2⟩

theorem unguarded (ok : Live p r v s)
    (plain : ∀ g, p.specFns[s.id]? = some g → route g ≠ some .divisor) :
    Carrier p s.ty (@mean (interpretation p r) p v s.term) := by
  obtain ⟨_,_,_,_,_,result⟩ := called ok (fun g idx rt => False.elim (plain g idx rt))
  exact result

#print axioms live
#print axioms called
#print axioms unguarded
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict
