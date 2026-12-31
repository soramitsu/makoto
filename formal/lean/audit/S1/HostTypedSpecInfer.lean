import HostTypedSpecResults
import HostTypedSpecProjection

/-! The bounded checker follows the source binders and argument order,
    validates every child, and refuses unsupported expressions and
    exhausted depth. No caller-supplied syntax classification is used. -/
namespace Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Meaning} {r : Table} {t : Schema.Ty}
  {v : Value} {d : Image} {w : IntTy} {i j : Nat} {e a b : Spec} {view : View}
variable {γ : Scope} {f : Func} {args : List Value} {st : Store} {x y : Image}
    {sp : Span} {z : Binder}

abbrev Test := Scope → Spec → Bool

def node (p : Schema.Program) (r : Table) (next : Test) (γ : Scope) : Spec → Bool
  | ⟨.Local i,t,_⟩ => decide (γ.param i = some t)
  | ⟨.Bound i,t,_⟩ => decide (γ.bound i = some t)
  | ⟨.Result,t,_⟩ => decide (γ.result = some t)
  | ⟨.Old a,t,_⟩ => decide (t = a.ty) && next γ a
  | ⟨.Int s,t,_⟩ => integral t && s.toInt?.any (fun n => decide (s = toString n))
  | ⟨.IntMax w,.Int u,_⟩ => decide (w = u)
  | ⟨.Lift a,.MathInt,_⟩ => integral a.ty && next γ a
  | ⟨.Not a,.Bool,_⟩ => decide (a.ty = .Bool) && next γ a
  | ⟨.Binary op a b,t,_⟩ => operands op a.ty b.ty t && next γ a && next γ b
  | ⟨.Machine op .U8 [a,b],.Int .U8,_⟩ =>
    decide ((op = .AddWrap ∨ op = .SubWrap) ∧ a.ty = .Int .U8 ∧ b.ty = .Int .U8) &&
      next γ a && next γ b
  | ⟨.Field a i,.Int w,_⟩ => field p a.ty i w && next γ a
  | ⟨.View a,.Seq (.Int w),_⟩ => sourceRow w a.ty && next γ a
  | ⟨.SeqLen a,.MathInt,_⟩ =>
    (match a.ty with | .Seq t => integral t | _ => false) && next γ a
  | ⟨.SeqIndex a i,t,_⟩ =>
    (integral t && decide (a.ty = .Seq t ∧ i.ty = .MathInt)) && next γ a && next γ i
  | ⟨.Call i xs,t,_⟩ => call p r i xs t && xs.all (next γ)
  | ⟨.If c a b,t,_⟩ =>
    decide (c.ty = .Bool ∧ a.ty = t ∧ b.ty = t) && next γ c && next γ a && next γ b
  | ⟨.Let ⟨i,_,u,none⟩ a b,t,_⟩ =>
    decide (a.ty = u ∧ b.ty = t) && next γ a && next (γ.bind i u) b
  | ⟨.Forall [⟨i,_,.MathInt,some (lo,hi)⟩] a,.Bool,_⟩ =>
    decide (lo.ty = .MathInt ∧ hi.ty = .MathInt ∧ a.ty = .Bool) &&
      next γ lo && next γ hi && next (γ.bind i .MathInt) a
  | ⟨.Match e [⟨.Some (some ⟨i,_,.Int w,none⟩),a⟩,⟨.None,b⟩],t,_⟩ =>
    decide (e.ty = .Option (.Int w) ∧ a.ty = t ∧ b.ty = t) &&
      next γ e && next (γ.bind i (.Int w)) a && next γ b
  | _ => false

def infer (p : Schema.Program) (r : Table) : Nat → Test
  | 0 => fun _ _ => false
  | n+1 => node p r (infer p r n)

theorem exhausted : infer p r 0 γ e = false := rfl

theorem count (m : Meaning) (p : Schema.Program) (view : View) (args : List Spec) :
    (@means m p view args).length = args.length := by
  induction args with
  | nil => rfl
  | cons _ _ ih => rw [means,List.length_cons,ih,List.length_cons]

theorem binaryRule {op : SpecBinOp}
    (ok : operands op a.ty b.ty t = true) (left : Sound p m γ a)
    (right : Sound p m γ b) (valid : Fits p γ view) :
    binary op (@mean m p view a) (@mean m p view b) =
      some (@mean m p view ⟨.Binary op a b,t,sp⟩) := by
  rw [mean]
  exact (computed ok (left _ valid) (right _ valid)).2

#print axioms count
#print axioms binaryRule
end Makoto.S1.Raw.Full.Goal.WindowsMeaning.Specifications
