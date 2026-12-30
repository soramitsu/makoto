import HostTypedDemandClosure

/-! Use the real entry arguments and loans, including the length of
    every restored slice. The numerical and slice facts remain true
    under every binder and every choice of current or old snapshot. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Roots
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

abbrev Slice (w : IntTy) := Schema.Ty.Slice (.Int w)

structure Frame (p : Schema.Program) (f : Func) (args : List Value) (v : View) : Prop where
  old : v.old = inputs args
  fixed : ∀ i, exclusive f i = false → v.cur i = inputs args i
  now : ∀ w, parameter f 0 = some (Slice w) → Carrier p (.Seq (.Int w)) (v.cur 0)
  saved : ∀ w, parameter f 0 = some (Slice w) → Carrier p (.Seq (.Int w)) (v.old 0)

theorem snapshot (ok : Frame p f args v) : Frame p f args {v with cur := v.old} :=
  ⟨ok.old,fun _ _ => congrFun ok.old _,ok.saved,ok.saved⟩

theorem bound (ok : Frame p f args v) : Frame p f args (v.bind i d) :=
  ⟨ok.old,ok.fixed,ok.now,ok.saved⟩

theorem scalar (ok : Static.Has p false (.Int w) out) : Fit p true (.Int w) (image out) := by
  cases ok with
  | gap bad => contradiction
  | number valid =>
    simp only [image,label,Option.getD_some]
    exact Fit.int (fun _ => valid)

theorem slice (ok : Static.Has p false (Slice w) out)
    (limit : out.children.length ≤ most p (.Int w)) :
    Carrier p (.Seq (.Int w)) (image out) := by
  cases ok with
  | gap bad => contradiction
  | slice size all =>
    simp only [image,label,Option.getD_some]
    apply Fit.slice
    · intro _
      rw [List.length_map]
      exact limit
    intro item mem
    obtain ⟨val,inside,rfl⟩ := List.mem_map.mp mem
    exact scalar (all val inside)

theorem entry (good : Static.Admissible p f args) (limits : Goal.Within p f args)
    (arg : parameter f 0 = some (Slice w)) :
    Carrier p (.Seq (.Int w)) (inputs args 0) := by
  obtain ⟨size,decl,atLocal,ty,_⟩ := parameterAt arg
  have pos : 0 < args.length := by rw [good.count]; exact size
  have atArg := List.getElem?_eq_getElem pos
  rw [inputs,atArg,Option.map_some,Option.getD_some]
  have typed := Static.fitsHas (good.typed _ _ _ atArg atLocal)
  rw [ty] at typed
  exact slice typed (limits _ _ _ _ atArg atLocal ty)

theorem before (good : Static.Admissible p f args) (limits : Goal.Within p f args) :
    Frame p f args (Bounds.before args) :=
  ⟨rfl,fun _ _ => rfl,fun _ => entry good limits,fun _ => entry good limits⟩

theorem after (good : Static.Admissible p f args) (limits : Goal.Within p f args)
    (loans : Execution.Loans p f store) (spans : Goal.Spans p f args store) :
    Frame p f args (Bounds.after f args store out) := by
  refine ⟨rfl,fun i no => ?_,?_,fun _ => entry good limits⟩
  · simp only [Bounds.after,finals,no,Bool.false_eq_true,if_false]
  intro w arg
  simp only [Bounds.after,finals]
  split
  · rename_i loan
    obtain ⟨size,decl,atLocal,ty,_,owned⟩ := parameterAt arg
    have pos : 0 < args.length := by rw [good.count]; exact size
    have atArg := List.getElem?_eq_getElem pos
    have typed := loans _ (owned loan) _ atLocal
    rw [ty] at typed
    have length := spans _ _ _ loan atArg atLocal (by rw [ty]; rfl)
    apply slice typed
    rw [length]
    exact limits _ _ _ _ atArg atLocal ty
  exact entry good limits arg

#print axioms snapshot
#print axioms bound
#print axioms entry
#print axioms after
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications.Demands.Typed.Roots
