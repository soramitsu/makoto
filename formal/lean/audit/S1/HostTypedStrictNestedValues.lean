import HostTypedStrictCases

/-! Strict inputs at the three kinds of calls to other declarations.
    In the total, a byte comes from an indexed input, an addition, or
    one of the two byte results. A computed result carrier alone does
    not assert permission to evaluate an inactive branch. -/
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

def octet : Spec → Bool
  | ⟨.SeqIndex ⟨.Local 0,_,_⟩ ⟨.Local 1,_,_⟩,.Int .U8,_⟩ => true
  | ⟨.Machine .AddWrap .U8 [_,_],.Int .U8,_⟩ => true
  | ⟨.Call j [_,_],.Int .U8,_⟩ => decide (j = 0 ∨ j = 1)
  | _ => false

theorem byteTerm (seq : v.cur 0 = row xs) (ix : v.cur 1 = .int x)
    (inside : Inside xs x) (ok : octet e = true) :
    Carrier p (.Int .U8) (@mean (interpretation p .total) p v e) := by
  letI : Meaning := interpretation p .total
  unfold octet at ok
  split at ok <;> try contradiction
  · rw [mean,mean,mean,seq,ix,Image.numInt]
    change Fit p true (.Int .U8) (WorkspaceModel.read8 (row xs) x)
    rw [readRow]
    obtain ⟨lo,hi⟩ := inside.1 x inside.2.1.1 inside.2.1.2
    apply Fit.int
    intro _
    change decide (0 ≤ Makoto.Seq.get xs x ∧ Makoto.Seq.get xs x < 256) = true
    exact decide_eq_true (by omega)
  · rw [mean]
    exact Fit.int (fun _ => addRange _ _)
  rw [mean]
  apply Strict.byte (of_decide_eq_true ok)
  rw [Specifications.count]
  rfl

theorem roleArgs {role : Role} (ready : Ready p i g ds) (rt : route g = some role) :
    Inputs role ds := by
  obtain ⟨idx,_,decl,label,atDecl,kind,args⟩ := ready
  cases Option.some.inj (atDecl.symm.trans idx)
  cases Option.some.inj (kind.symm.trans rt)
  exact args

theorem workspaceArgs (params : g.params = [0,1]) (rt : route g = some .visit)
    (ready : Ready p i g ds) (first : octet a = true) (second : octet b = true) :
    Fits p [.Int .U8,.Int .U8] (@means (interpretation p .total) p (.given g ds) [a,b]) := by
  obtain ⟨xs,n,domain,rfl⟩ := roleArgs ready rt
  have seq : (View.given g [row xs,.int n]).cur 0 = row xs := by simp [View.given,params,List.lookup_cons]
  have ix : (View.given g [row xs,.int n]).cur 1 = .int n := by simp [View.given,params,List.lookup_cons]
  letI : Meaning := interpretation p .total
  rw [means,means,means]
  exact ⟨byteTerm seq ix domain first,byteTerm seq ix domain second,trivial⟩

theorem echoArgs (params : g.params = [0]) (typed : types g = [.Seq (.Int .U8)])
    (ready : Ready p i g ds) (pos : Span) (t u : Schema.Ty) (span : Span) :
    Fits p [.Seq (.Int .U8),.MathInt]
      (@means m p (.given g ds) [⟨.Local 0,t,pos⟩,⟨.SeqLen a,u,span⟩]) := by
  have values := ready.2.1.2
  rw [typed] at values
  match ds with
  | [d] =>
    have root : (View.given g [d]).cur 0 = d := by simp [View.given,params,List.lookup_cons]
    rw [means,means,means,mean,root,mean]
    rw [Fits] at values
    exact ⟨values.1,Fit.math,trivial⟩
  | [] | _::_::_ => simp [Fits] at values

theorem divisionArgs (params : g.params = [0,1]) (rt : route g = some .divisor)
    (ready : Ready p i g ds) (pos : Span) (t u : Schema.Ty) (span : Span) :
    @means m p (.given g ds) [⟨.Local 0,t,pos⟩,⟨.Local 1,u,span⟩] = ds := by
  obtain ⟨_,_,_,rfl⟩ := roleArgs ready rt
  simp [means,mean,View.given,params,List.lookup_cons]

#print axioms workspaceArgs
#print axioms echoArgs
#print axioms divisionArgs
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict.Nested
