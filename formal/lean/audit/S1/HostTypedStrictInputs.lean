import HostTypedDemandRoots

/-! Check the strict carriers of all contract call arguments, including
    direct machine words and lifted elements of immutable arrays. The
    sequence path proof separately establishes that selected reads do
    not use the default element. -/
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

def fixed (f : Func) (i : Nat) (t : Schema.Ty) :=
  decide (parameter f i = some t ∧ exclusive f i = false)

def argument (f : Func) : Spec → Bool
  | ⟨.Local i,.Int w,_⟩ => fixed f i (.Int w)
  | ⟨.Lift ⟨.Local i,.Int w,_⟩,.MathInt,_⟩ => fixed f i (.Int w)
  | ⟨.Lift ⟨.SeqIndex ⟨.View ⟨.Local i,.Array (.Int w) n,_⟩,_,_⟩ _,.Int u,_⟩,.MathInt,_⟩ =>
    decide (u = w) && fixed f i (.Array (.Int w) n)
  | ⟨.View ⟨.Local 0,_,_⟩,.Seq (.Int w),_⟩ |
    ⟨.View ⟨.Old ⟨.Local 0,_,_⟩,_,_⟩,.Seq (.Int w),_⟩ =>
    decide (parameter f 0 = some (Roots.Slice w))
  | ⟨.SeqLen _,.MathInt,_⟩ => true
  | _ => false

theorem wordInput (good : Static.Admissible p f args) (frame : Roots.Frame p f args v)
    (ok : fixed f i (.Int w) = true) : Fit p true (.Int w) (v.cur i) := by
  obtain ⟨read,equal⟩ := of_decide_eq_true ok
  obtain ⟨size,decl,atLocal,ty,_⟩ := parameterAt read
  have pos : i < args.length := by rw [good.count]; exact size
  have atArg := List.getElem?_eq_getElem pos
  have typed := Static.fitsHas (good.typed _ _ _ atArg atLocal)
  rw [ty] at typed
  rw [frame.fixed _ equal,inputs,atArg,Option.map_some,Option.getD_some]
  exact Roots.scalar typed

theorem arrayRow {n : Nat} (ok : Rep p (.Array (.Int w) n) d) : ∃ xs, d = row xs := by
  obtain ⟨xs,eq,_⟩ := viewed (w:=w) (by simp [sourceRow]) ok
  exact ⟨xs,eq⟩

theorem strictArgument (good : Static.Admissible p f args) (frame : Roots.Frame p f args v)
    (ok : argument f e = true) : Carrier p e.ty (@mean m p v e) := by
  unfold argument at ok
  split at ok <;> try contradiction
  · rw [mean]
    exact wordInput good frame ok
  · rw [mean,mean]
    have typed := wordInput good frame ok
    generalize v.cur _ = d at typed ⊢
    cases typed
    exact Fit.math
  · obtain ⟨same,allowed⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨input,immutable⟩ := of_decide_eq_true allowed
    have array := actual good input
    obtain ⟨xs,rowEq⟩ := arrayRow array
    cases of_decide_eq_true same
    rw [mean,mean,mean,mean,frame.fixed _ immutable,rowEq,seqGet (by rfl)]
    exact Fit.math
  · rw [mean,mean]
    exact frame.now _ (of_decide_eq_true ok)
  · rw [mean,mean,mean]
    exact frame.saved _ (of_decide_eq_true ok)
  · rw [mean]
    exact Fit.math

theorem strictList (good : Static.Admissible p f args) (frame : Roots.Frame p f args v)
    (ok : es.all (argument f) = true) : Fits p (es.map (·.ty)) (@means m p v es) := by
  induction es with
  | nil => rw [means]; trivial
  | cons _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [means,List.map_cons]
    exact ⟨strictArgument good frame ok.1,ih ok.2⟩

theorem signature (good : Static.Admissible p f args) (frame : Roots.Frame p f args v)
    (ok : es.all (argument f) = true) (check : Specifications.call p r i es t = true)
    (idx : p.specFns[i]? = some g) : Signature p g (@means m p v es) := by
  obtain ⟨h,lookup,params,typesEq,_⟩ := declared check
  cases Option.some.inj (lookup.symm.trans idx)
  have count := congrArg List.length typesEq
  simp only [List.length_map] at count
  exact ⟨by rw [params,count],by rw [types,typesEq];exact strictList good frame ok⟩

#print axioms strictArgument
#print axioms signature
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Strict
