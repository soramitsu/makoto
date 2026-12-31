import HostProjectedAppliedCall

/-! A postcondition may index the result of a sequence-valued
    application. Use the generator's actual bound at that point, after
    discharging the declaration and argument checks. -/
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

def operand (p : Schema.Program) (f : Func) (E : Goal.Env) (last : Bool) : Spec → Bool
  | ⟨.Call i xs,ty',_⟩ => call p f E last i xs ty'
  | ⟨.SeqIndex ⟨.Call i xs,ty,_⟩ y,_,_⟩ => call p f E false i xs ty && Ensure.enabled y
  | x => Ensure.enabled x

variable [m : Goal.Meaning]

inductive Evaluated (p : Schema.Program) (u : Goal.View) : Spec → Prop where
  | basic {x : _} (legal : Ensure.enabled x = true) (safe : Ensure.Safe p u x) : Evaluated p u x
  | direct {i : Nat} {xs : List Spec} {ty : Schema.Ty} {sp : Schema.Span} (run : Called p u i xs ty sp) :
      Evaluated p u ⟨.Call i xs,ty,sp⟩
  | index {i : Nat} {xs : List Spec} {ty : Schema.Ty} {sp : Schema.Span} {y : Spec} {d : Schema.Ty} {here : Schema.Span}
      (run : Called p u i xs ty sp) (safe : Ensure.Safe p u y)
      (lo : 0 ≤ (Goal.mean p u y).num)
      (hi : (Goal.mean p u y).num <
        ((Goal.mean p u ⟨.Call i xs,ty,sp⟩).children.length : Int)) :
      Evaluated p u ⟨.SeqIndex ⟨.Call i xs,ty,sp⟩ y,d,here⟩

theorem evaluated {last : Bool} (law : Goal.Follows p m)
    (source : Inputs f u) (shown : Goal.Shows p ρ E u)
    (hit : operand p f E last x = true)
    (made : Goal.duties p E S x = some (ds,T)) (base : Duty.Ready p ρ S)
    (ok : Duty.Satisfied p ρ ds) :
    (last = false → T = S) ∧ Evaluated p u x := by
  unfold operand at hit
  split at hit
  · obtain ⟨unchanged,run⟩ := called law source shown hit made base ok
    exact ⟨unchanged,.direct run⟩
  · rename_i j es ty' pos k d here
    obtain ⟨hit,allow⟩ := Bool.and_eq_true_iff.mp hit
    rw [Goal.duties] at made
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at made
    obtain ⟨_,_,first,_,_,second,seq,read,ix,key,rfl,rfl⟩ := made
    obtain ⟨both,paid⟩ := Duty.splitDuties ok
    obtain ⟨one,two⟩ := Duty.splitDuties both
    obtain ⟨unchanged,run⟩ := called law source shown hit first base one
    cases unchanged rfl
    obtain ⟨rfl,right⟩ := Ensure.interpret shown allow second
    have hx : ix.val p ρ = Goal.mean p u k := Goal.renders k shown key
    have hs : seq.val p ρ = Goal.mean p u ⟨.Call j es,ty',pos⟩ :=
      Goal.renders ⟨.Call j es,ty',pos⟩ shown read
    have bound := Duty.owed base paid
    simp only [Goal.Term.inside,Goal.Term.and,Goal.Term.le,Goal.Term.lt,Goal.Term.holdsAnd,
      Goal.Term.holdsLe,Goal.Term.holdsLt,Goal.Term.valLen,Goal.Term.valInt,Goal.Image.numInt,
      hx,hs] at bound
    exact ⟨fun _ => rfl,.index run (right two base) bound.1 bound.2⟩
  obtain ⟨stable,safe⟩ := Ensure.interpret shown hit made
  exact ⟨fun _ => stable,.basic hit (safe ok base)⟩

#print axioms evaluated
end Makoto.S1.HostReserve.Projected.Applied
