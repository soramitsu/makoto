import HostProjectedOptionPath

/-! Read the two sets of obligations from the decoded match. The
    generator names the payload only in the Some arm. Both arms see
    an explicit test of the result tag. -/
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
    {σ : Goal.Sym} {z : Int} {w : IntTy} {name : String} {pos : Schema.Span}
    {entry : List (Option Goal.Term)} {out : Option Goal.Term} {a : Goal.Term}
    {v : Full.Value} {t : Store} {args : List Full.Value}

def expr (w : IntTy) (i : Nat) (name : String) (x y : Spec) (pos sp : Schema.Span) : Spec :=
  ⟨.Match ⟨.Result,.Option (.Int w),pos⟩
    [⟨.Some (some ⟨i,name,.Int w,none⟩),x⟩,⟨.None,y⟩],.Bool,sp⟩

def yes (a : Goal.Term) := (Goal.Term.isSome a).eq .yes
def no (a : Goal.Term) := (Goal.Term.isSome a).eq .no

def same (σ : Goal.Sym) (a : Goal.Term) (w : IntTy) :=
  a.eq (.node (.Option (.Int w)) .some (.cons (σ.scope.next (.Int w)) .nil))

def opened (σ : Goal.Sym) (a : Goal.Term) (w : IntTy) (i : Nat) (name : String)
    (ws : List Goal.Term) :=
  (σ.scope.assume [yes a]).open i name (.Int w) (same σ a w :: ws)

theorem yesArm (E : Goal.Env) :
    Goal.openArm p (.Option (.Int w)) a (.Some (some ⟨i,name,.Int w,none⟩))
      E (σ.scope.assume [yes a]) =
      (do let ws ← Goal.wf p (.Int w) (σ.scope.next (.Int w))
          return (E.bind i (σ.scope.next (.Int w)),opened σ a w i name ws)) := by rfl

theorem issued (made : Goal.defined p E σ.scope (expr w i name x y pos sp) = some ds) :
    ∃ a ws left right,
      E.result = some a ∧ Goal.wf p (.Int w) (σ.scope.next (.Int w)) = some ws ∧
      Goal.defined p (E.bind i (σ.scope.next (.Int w))) (opened σ a w i name ws) x = some left ∧
      Goal.defined p E (σ.assume (no a)).scope y = some right ∧ ds = left ++ right := by
  have render : Goal.render p E false ⟨.Result,.Option (.Int w),pos⟩ = E.result := by
    cases E with
    | mk _ _ r _ => cases r <;> rfl
  have first : ∀ a, Goal.armTag p (.Option (.Int w)) a [] (.Some (some ⟨i,name,.Int w,none⟩)) =
      some (yes a) := fun _ => rfl
  have second : ∀ a ts, Goal.armTag p (.Option (.Int w)) a ts .None = some (no a) :=
    fun _ _ => rfl
  have empty : ∀ a, Goal.openArm p (.Option (.Int w)) a .None E (σ.scope.assume [no a]) =
      some (E,(σ.assume (no a)).scope) := fun _ => rfl
  simp only [expr,Goal.defined,Goal.duties,render,Goal.dutiesArms,first,second,yesArm,empty,
    Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.map_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq,Prod.exists,List.nil_append,List.append_nil] at made
  obtain ⟨_,_,⟨a,ret,_,⟨_,_,⟨ws,range,rfl,rfl⟩,_,_,left,_,⟨_,_,right,rfl⟩,rfl⟩,rfl,rfl⟩,rfl⟩ := made
  exact ⟨a,ws,_,_,ret,range,Option.map_eq_some_iff.mpr ⟨_,left,rfl⟩,
    Option.map_eq_some_iff.mpr ⟨_,right,rfl⟩,rfl⟩

#print axioms yesArm
#print axioms issued
end Makoto.S1.HostReserve.Projected.OptionCases
