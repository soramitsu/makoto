import DataErasedVarintRows

/-! Render the decoded specification bodies under the actual arity. -/
namespace Makoto.S1.Raw.Full.Goal.Erased.Varint
open Schema
set_option autoImplicit false
set_option maxHeartbeats 7600000
set_option maxRecDepth 8192
attribute [local instance] wire

def x (i : Nat) := Term.var (.free i .MathInt)

def vars (n : Nat) : Env :=
  let terms := [some (x 0),some (x 1),some (x 2),some (x 3)].take n
  ⟨terms,terms,none,[]⟩

def env (a b c d : Image) : Valuation
  | .free 0 _ => a
  | .free 1 _ => b
  | .free 2 _ => c
  | .free 3 _ => d
  | _ => .unit

def conforms (p : Program) (i : Nat) (t : Term) (args : List Ty) (ret : Ty)
    (rec' : Bool := false) : Bool :=
  p.specFns[i]?.any fun g =>
    decide (args.length ≤ 4 ∧ g.params = List.range args.length ∧
      g.locals.map (·.ty) = args ∧ g.ret = ret ∧ g.recursive = rec' ∧
      g.requires = [] ∧ render p (vars args.length) false g.body = some t)

abbrev bytes := Ty.Seq (.Int .U8)
abbrev math := Ty.MathInt
abbrev seq3 := [bytes,math,math]
abbrev seq4 := [bytes,math,math,math]

def Equation (p : Program) (i : Nat) : Prop :=
  ∃ g, p.specFns[i]? = some g ∧ ∀ xs : List Image, xs.length = g.params.length →
    Meaning.value i xs = mean p (.given g xs) g.body ∧
    (Meaning.truth i xs ↔ (mean p (.given g xs) g.body).yes)

variable {p : Program} {g : SpecFn} {n i : Nat} {a b c d : Image} {t : Term}
    {args : List Ty} {ty : Ty} {rec' : Bool}

theorem shown (size : n ≤ 4) (ids : g.params = List.range n) :
    Shows p (env a b c d) (vars n) (.given g ([a,b,c,d].take n)) := by
  have atSlot : ∀ l u, (vars n).cur[l]? = some (some u) →
      u.val p (env a b c d) = (View.given g ([a,b,c,d].take n)).cur l := by
    intro l u eq
    match n,l with
    | _+5,_ => omega
    | 0,_ | 1,_+1 | 2,_+2 | 3,_+3 | 4,_+4 => simp [vars] at eq
    | 1,0 | 2,0 | 2,1 | 3,0 | 3,1 | 3,2 | 4,0 | 4,1 | 4,2 | 4,3 =>
      simp [vars] at eq
      subst u
      simp [View.given,ids,x,env] <;> rfl
  exact ⟨atSlot,atSlot,by simp [vars],by simp [vars]⟩

theorem fourInputs {xs : List Image} (len : xs.length = n) (size : n ≤ 4) :
    ∃ a b c d : Image, xs = [a,b,c,d].take n := by
  subst n
  match xs with
  | [] => exact ⟨.unit,.unit,.unit,.unit,rfl⟩
  | [a] => exact ⟨a,.unit,.unit,.unit,rfl⟩
  | [a,b] => exact ⟨a,b,.unit,.unit,rfl⟩
  | [a,b,c] => exact ⟨a,b,c,.unit,rfl⟩
  | [a,b,c,d] => exact ⟨a,b,c,d,rfl⟩
  | _::_::_::_::_::_ => simp at size

theorem equation (ok : conforms p i t args ty rec' = true)
    (spec : ∀ a b c d, t.val p (env a b c d) = interpret i ([a,b,c,d].take args.length)) :
    Equation p i := by
  obtain ⟨fn,idx,checks⟩ := (Option.any_eq_true ..).mp ok
  obtain ⟨size,params,_,_,_,_,rendered⟩ := of_decide_eq_true checks
  refine ⟨fn,idx,fun xs len => ?_⟩
  rw [params,List.length_range] at len
  obtain ⟨a,b,c,d,rfl⟩ := fourInputs len size
  have actual : t.val p (env a b c d) = mean p (.given fn ([a,b,c,d].take args.length)) fn.body :=
    renders fn.body (shown size params) rendered
  rw [← actual,spec]
  exact ⟨rfl,Iff.rfl⟩

#print axioms equation
end Makoto.S1.Raw.Full.Goal.Erased.Varint
