import HostTypedForkPostScalar

/-! Scalar contracts use the logical arguments, the state of mutable
    parameters at return, and the return value. Unknown expressions do
    not supply a value. Both arms of a conditional must be supported. -/
namespace Makoto.S1.Cooperative.Network.Typed.Fork.Post
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 8192


def Scalar.fits (x : Scalar) (ty : Schema.Ty) : Bool :=
  match x,Goal.peel ty with
  | .unit,.Unit | .bit _,.Bool | .int _,.MathInt => true
  | .int n,.Int t => Raw.Data.inRange t n
  | _,_ => false

def allowed (op : SpecBinOp) (x y : Scalar) : Bool :=
  match op,x,y with
  | .Eq,.unit,.unit | .Ne,.unit,.unit => true
  | .Eq,.bit _,.bit _ | .Ne,.bit _,.bit _ | .And,.bit _,.bit _ | .Or,.bit _,.bit _
  | .Implies,.bit _,.bit _ | .Iff,.bit _,.bit _ => true
  | .Div,.int _,.int b | .Mod,.int _,.int b => b != 0
  | .Eq,.int _,.int _ | .Ne,.int _,.int _ | .Lt,.int _,.int _ | .Le,.int _,.int _
  | .Ge,.int _,.int _ | .Gt,.int _,.int _ | .Add,.int _,.int _ | .Sub,.int _,.int _
  | .Mul,.int _,.int _ => true
  | _,_,_ => false

def pair : MachineOp → Bool
  | .AddWrap | .SubWrap | .MulWrap | .BitAnd | .BitOr | .BitXor => true
  | _ => false

def layer (p : Schema.Program) (f : Func) (sub : Goal.View → Spec → Option Scalar)
    (v : Goal.View) : Spec → Option Scalar
  | ⟨.Local i,ty,_⟩ => do
    guard (i < f.params.length)
    let d ← f.locals[i]?
    guard (!d.ghost && decide (d.ty = ty))
    read (v.cur i)
  | ⟨.Result,ty,_⟩ => do
    guard (ty = f.ret)
    read v.result
  | ⟨.Old a,ty,_⟩ => do
    guard (a.ty = ty)
    sub {v with cur := v.old} a
  | ⟨.Int s,_,_⟩ => do return .int (← s.toInt?)
  | ⟨.IntMin t,_,_⟩ => some (.int (Goal.low t))
  | ⟨.IntMax t,_,_⟩ => some (.int (Goal.high t))
  | ⟨.Bool b,_,_⟩ => some (.bit b)
  | ⟨.Unit,_,_⟩ => some .unit
  | ⟨.Lift a,ty,_⟩ => do
    guard (ty = .MathInt)
    sub v a
  | ⟨.View a,_,_⟩ => sub v a
  | ⟨.Not a,_,_⟩ => do
    let .bit b ← sub v a | none
    return .bit (!b)
  | ⟨.Neg a,_,_⟩ => do
    let .int i ← sub v a | none
    return .int (-i)
  | ⟨.Binary op a b,_,_⟩ => do
    let x ← sub v a
    let y ← sub v b
    guard (allowed op x y)
    return binary op (Goal.isBool p a.ty) x y
  | ⟨.Machine op t [a,b],ty,_⟩ => do
    guard (pair op && decide (ty = .Int t ∧ a.ty = ty ∧ b.ty = ty))
    let .int i ← sub v a | none
    let .int j ← sub v b | none
    return .int (Goal.wordMean op t i j)
  | ⟨.If c a b,ty,_⟩ => do
    guard (a.ty = ty ∧ b.ty = ty)
    let .bit t ← sub v c | none
    let x ← sub v a
    let y ← sub v b
    return if t then x else y
  | _ => none

def eval (p : Schema.Program) (f : Func) : Nat → Goal.View → Spec → Option Scalar
  | 0,_,_ => none
  | n+1,v,e => do
    let x ← layer p f (eval p f n) v e
    guard (x.fits e.ty)
    return x

def clauses (p : Schema.Program) (f : Func) (args : List Raw.Full.Value)
    (t : Store) (v : Raw.Full.Value) :=
  let env : Goal.View := ⟨Goal.finals f (Goal.inputs args) t,Goal.inputs args,Goal.image v,fun _ => .unit⟩
  !f.ensures.isEmpty && f.ensures.all fun clause =>
    decide (clause.prop.ty = .Bool ∧ eval p f 64 env clause.prop = some (.bit true))

variable [Goal.Meaning] {p : Schema.Program} {f : Func} {v : Goal.View}
    {e : Spec} {z : Scalar} {n : Nat}

theorem layerSound {sub : Goal.View → Spec → Option Scalar}
    (ih : ∀ {w a x}, sub w a = some x → x.image = Goal.mean p w a)
    (ok : layer p f sub v e = some z) : z.image = Goal.mean p v e := by
  unfold layer at ok
  split at ok <;> try contradiction
  all_goals rw [Goal.mean]
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,_,hit⟩ := ok
    exact observed hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,hit⟩ := ok
    exact observed hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,hit⟩ := ok
    exact ih hit
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,num,rfl⟩ := ok
    rw [num]; rfl
  · cases ok; rfl
  · cases ok; rfl
  · cases ok; rfl
  · cases ok; rfl
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,hit⟩ := ok
    exact ih hit
  · exact ih ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,hit,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i b
    cases ok
    rw [← ih hit]
    cases b <;> simp [Scalar.image,Goal.judged,Goal.Image.yes,Goal.Image.bool]
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,hit,ok⟩ := ok
    split at ok <;> try contradiction
    cases ok
    rw [← ih hit]
    rfl
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,a,_,b,_,_,rfl⟩ := ok
    rw [← ih a,← ih b]
    exact computed _ _ _ _
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,a,ok⟩ := ok
    split at ok <;> try contradiction
    simp only [Option.bind_eq_some_iff] at ok
    obtain ⟨_,b,ok⟩ := ok
    split at ok <;> try contradiction
    cases ok
    rw [← ih a,← ih b]
    rfl
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,c,ok⟩ := ok
    split at ok <;> try contradiction
    rename_i test
    simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨_,a,_,b,rfl⟩ := ok
    rw [← ih c,← ih a,← ih b]
    cases test <;> simp [Goal.either,trueImage]

#print axioms layerSound
end Makoto.S1.Cooperative.Network.Typed.Fork.Post
