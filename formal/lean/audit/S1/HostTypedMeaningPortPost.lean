import HostTypedMeaningSumPost

/-! Both result arms of the port parser query the very same byte slice.
    Its bounds hold for every admissible argument. The decimal call
    reads exactly the length of that slice. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Execution
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {m : Meaning} {r : Table}
  {args : List Value} {t : Store} {v : Value} {e : Spec}

def parser (p : Schema.Program) (f : Func) (e : Spec) : Bool :=
  decide (1 < p.specFns.length) &&
  match f.locals,f.params,e with
  | ⟨_,.Slice (.Int .U8),_,_,_⟩ :: _,⟨0,.Ref⟩ :: _,
    ⟨.Match ⟨.Result,_,_⟩ [
      ⟨.Some (some ⟨0,_,_,none⟩),
        ⟨.Binary .And
          ⟨.Call 1 [⟨.View ⟨.Local 0,_,_⟩,_,_⟩],.Bool,_⟩
          ⟨.Binary .Eq
            ⟨.Lift ⟨.Bound 0,_,_⟩,_,_⟩
            ⟨.Call 0 [⟨.View ⟨.Local 0,_,_⟩,_,_⟩,
              ⟨.SeqLen ⟨.View ⟨.Local 0,_,_⟩,_,_⟩,_,_⟩],.MathInt,_⟩,_,_⟩,_,_⟩⟩,
      ⟨.None,⟨.Not ⟨.Call 1 [⟨.View ⟨.Local 0,_,_⟩,_,_⟩],.Bool,_⟩,_,_⟩⟩],_,_⟩ => true
  | _,_,_ => false

theorem parsed (defs : accepts p .service = true) (law : Follows p m)
    (good : Static.Admissible p f args) (ok : parser p f e = true) :
    Compared p m .service f args t v e := by
  obtain ⟨index,form⟩ := Bool.and_eq_true_iff.mp ok
  have bound := of_decide_eq_true index
  split at form <;> try contradiction
  rename_i locals params
  have pos : 0 < args.length := by rw [good.count,params]; simp
  have has : Static.Has p false (.Slice (.Int .U8)) args[0] :=
    Static.fitsHas (good.typed 0 _ _ (List.getElem?_eq_getElem pos) (by rw [locals]; rfl))
  obtain ⟨xs,x,bytes⟩ := byteInput has
  have first : finals f (inputs args) t 0 = row xs := by
    simp [finals,exclusive,params,inputs,pos,x]
  have port := propext (agrees (m := m) defs law 1 [row xs] bound ⟨xs,bytes,rfl⟩).2
  have decimal (n : Int) := (agrees (m := m) defs law 0 [row xs,.int n]
    (by omega) ⟨xs,n,bytes,rfl⟩).1
  have math : isBool p .MathInt = false := rfl
  have prop : isBool p .Bool = true := rfl
  simp only [Compared,mean,means,meanArms,View.names,variantOf,View.parts,View.bind,math,prop,
    Bool.false_eq_true,if_false,if_true,first,port,decimal]

#print axioms parsed
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Execution
