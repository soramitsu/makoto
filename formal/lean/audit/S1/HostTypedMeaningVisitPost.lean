import HostTypedMeaningSumPost

/-! Accumulation takes two values; the recursive total call takes
    the old byte slice and a still in-bounds starting index. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Execution
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {m : Meaning} {r : Table}
  {args : List Value} {t : Store} {v : Value} {e : Spec}

def totals (p : Schema.Program) (f : Func) (e : Spec) : Bool :=
  decide (1 < p.specFns.length) &&
  match e with
  | ⟨.Binary .Eq ⟨.Result,_,_⟩
      ⟨.Call 0 [⟨.Local _,_,_⟩,⟨.Local _,_,_⟩],.Int .U8,_⟩,_,_⟩ => true
  | ⟨.Binary .Eq ⟨.Result,_,_⟩
      ⟨.Call 1 [
        ⟨.View ⟨.Old ⟨.Local 0,_,_⟩,_,_⟩,_,_⟩,
        ⟨.Lift ⟨.Local 1,_,_⟩,_,_⟩],.Int .U8,_⟩,_,_⟩ => visit f
  | _ => false

theorem visited (defs : accepts p .total = true) (law : Follows p m)
    (good : Static.Admissible p f args) (needs : @Requires m p f args)
    (ok : totals p f e = true) : Compared p m .total f args t v e := by
  obtain ⟨index,form⟩ := Bool.and_eq_true_iff.mp ok
  have bound := of_decide_eq_true index
  have byte : isBool p (.Int .U8) = false := rfl
  split at form <;> try contradiction
  · have plus (x y : Image) := (agrees (m := m) defs law 0 [x,y]
      (by omega) ⟨x,y,rfl⟩).1
    simp only [Compared,mean,means,byte,Bool.false_eq_true,if_false,plus]
  · obtain ⟨xs,i,first,second,inside⟩ := visitDomain form good needs
    have total := (agrees (m := m) defs law 1 [row xs,.int i] bound ⟨xs,i,inside,rfl⟩).1
    have num : finals f (inputs args) t 1 = .int i := by
      unfold visit at form
      split at form <;> try contradiction
      rename_i _ params
      simp [finals,exclusive,params,second]
    simp only [Compared,mean,means,byte,Bool.false_eq_true,if_false,first,num,total]

#print axioms visited
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Execution
