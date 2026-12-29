import DataGoalShape

/-! Contract expressions: their meaning on logical values, and the formulas
    and definedness conditions that the generator writes for them. The
    meaning does not mention the generator. -/
namespace Makoto.S1.Raw.Full.Goal
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

variable [Meaning]

/-! Machine words as terms. -/

namespace Term
def wrap (a : Term) (t : IntTy) : Term :=
  if Data.signed t then bin .sub (bin .mod (bin .add a (int (2^(Data.bits t - 1)))) (int (2^Data.bits t)))
      (int (2^(Data.bits t - 1)))
  else bin .mod a (int (2^Data.bits t))

end Term

/-- A constant shift count within the width. -/
def count (k : Option Int) (t : IntTy) : Option Nat := do
  let k ← k
  guard (0 ≤ k ∧ k < Data.bits t)
  return k.toNat

/-- `2^b` as a literal, or as `Makoto.pow2 b`. -/
def power (b : Term) : Option Nat → Term
  | some c => .int (2^c)
  | none => .pow b

/-- The exact value before any wrap or check. -/
def wordTerm (op : MachineOp) (t : IntTy) (a b : Term) (k : Option Nat) : Term :=
  let bits := fun o => Term.word o (Data.bits t) (Data.signed t) a b
  match op with
  | .Cast => a
  | .CastWrap => a.wrap t
  | .BitAnd => bits .band
  | .BitOr => bits .bor
  | .BitXor => bits .bxor
  | .BitNot => if Data.signed t then .bin .sub (.neg a) (.int 1) else .bin .sub (.int (2^Data.bits t - 1)) a
  | .Shl => .bin .mul a (power b k)
  | .ShlWrap => (Term.bin .mul a (power b k)).wrap t
  | .Shr => .bin .div a (power b k)
  | .AddWrap => (Term.bin .add a b).wrap t
  | .SubWrap => (Term.bin .sub a b).wrap t
  | .MulWrap => (Term.bin .mul a b).wrap t

/-- Machine operations on integers, by the functions of the data semantics. -/
def wordMean (op : MachineOp) (t : IntTy) (a b : Int) : Int :=
  let w := Data.bits t
  let sg := Data.signed t
  match op with
  | .Cast => a
  | .CastWrap => wrap sg w a
  | .BitAnd => wrap sg w (word w a &&& word w b : Nat)
  | .BitOr => wrap sg w (word w a ||| word w b : Nat)
  | .BitXor => wrap sg w (word w a ^^^ word w b : Nat)
  | .BitNot => if sg then -a - 1 else 2^w - 1 - a
  | .Shl => a * 2^b.toNat
  | .ShlWrap => wrap sg w (a * 2^b.toNat)
  | .Shr => a / 2^b.toNat
  | .AddWrap => wrap sg w (a+b)
  | .SubWrap => wrap sg w (a-b)
  | .MulWrap => wrap sg w (a*b)

/-! Meaning. -/

/-- What locals, `old`, `result` and bound variables denote. -/
structure View where
  cur : Nat → Image
  old : Nat → Image
  result : Image
  bound : Nat → Image

def View.bind (v : View) (i : Nat) (d : Image) : View := {v with bound := fun j => if j = i then d else v.bound j}

def intOp : SpecBinOp → Op
  | .Add => .add | .Sub => .sub | .Mul => .mul | .Div => .div | .Mod => .mod
  | .Eq => .eq | .Ne => .ne | .Lt => .lt | .Le => .le | .Gt => .gt | .Ge => .ge
  | .And => .and | .Or => .or | .Implies => .imp | .Iff => .iff

def isBool (p : Program) (t : Ty) : Bool := decide (Static.strip p 64 t = .Bool)

open Classical in
noncomputable def either (c : Prop) (a b : Image) : Image := if c then a else b

/-- The meaning of an infix operator. `q` says that `==` compares formulas. -/
noncomputable def meanBinary (op : SpecBinOp) (q : Bool) (x y : Image) : Image :=
  match op with
  | .Add | .Sub | .Mul | .Div | .Mod => .int (numeric (intOp op) x.num y.num)
  | .And => judged (x.yes ∧ y.yes)
  | .Or => judged (x.yes ∨ y.yes)
  | .Implies => judged (x.yes → y.yes)
  | .Iff => judged (x.yes ↔ y.yes)
  | .Eq => judged (if q then x.yes ↔ y.yes else x = y)
  | .Ne => judged ¬(if q then x.yes ↔ y.yes else x = y)
  | .Lt | .Le | .Gt | .Ge => judged (compared (intOp op) x.num y.num)

/-- The type under every `Box`. -/
def peel : Ty → Ty
  | .Box t => peel t
  | t => t

def elementOf (t : Ty) : Option Ty :=
  match peel t with
  | .Array t _ | .Slice t | .Seq t => some t
  | _ => none

/-- The variant and the binders of a pattern for an enum or `Option`. -/
def variantOf : SpecPattern → Option (Nat × List (Option Binder))
  | .Some b => some (1,[b])
  | .None => some (0,[])
  | .Variant k => some (k,[])
  | .Bind k bs => some (k,bs)
  | _ => none

def View.parts (p : Program) (ty : Ty) (k : Nat) (d : Image) : List (Option Binder) → Nat → View → View
  | [],_,v => v
  | none::bs,i,v => View.parts p ty k d bs (i+1) v
  | some b::bs,i,v => View.parts p ty k d bs (i+1) (v.bind b.id (inside p ty k i d))

/-- The name of a payload in the arm for the pattern. -/
def View.names (p : Program) (ty : Ty) (d : Image) (pat : SpecPattern) (v : View) : View :=
  match variantOf pat with
  | some (k,bs) => v.parts p ty k d bs 0
  | none => v

/-- The last arm of a match on a `Bool` needs no test. -/
def final : SpecPattern → List SpecArm → Bool
  | .Bool _,[] => true
  | _,_ => false

def wild : SpecPattern → Bool
  | .Wildcard => true
  | _ => false

/-- Whether a value of the type `ty` matches a pattern. -/
def Matches (ty : Ty) (d : Image) : SpecPattern → Prop
  | .Wildcard => True
  | .Int s => d = .int (s.toInt?.getD 0)
  | .Bool b => d = .bool b
  | .Some _ => tagged ty d = 1
  | .None => tagged ty d = 0
  | .Variant k | .Bind k _ => tagged ty d = k

section
variable (p : Program)

mutual
/-- The logical value of an expression. Arithmetic is exact, `/` and `%` are
    those of Lean, and every formula is `true` or `false`. A quantifier with a
    range is over the integers, and one with a type over its values. A
    construct outside the fragment has a dummy value. The generator refuses it
    in a contract, and `grounded` in the body of a specification function. -/
noncomputable def mean (v : View) : Spec → Image
  | ⟨.Local l,_,_⟩ => v.cur l
  | ⟨.Bound i,_,_⟩ => v.bound i
  | ⟨.Result,_,_⟩ => v.result
  | ⟨.Old a,_,_⟩ => mean {v with cur := v.old} a
  | ⟨.Int s,_,_⟩ => .int (s.toInt?.getD 0)
  | ⟨.Bool b,_,_⟩ => .bool b
  | ⟨.Unit,_,_⟩ => .unit
  | ⟨.IntMin t,_,_⟩ => .int (low t)
  | ⟨.IntMax t,_,_⟩ => .int (high t)
  | ⟨.Lift a,_,_⟩ => mean v a
  | ⟨.Not a,_,_⟩ => judged ¬(mean v a).yes
  | ⟨.Neg a,_,_⟩ => .int (-(mean v a).num)
  | ⟨.Binary op a b,_,_⟩ => meanBinary op (isBool p a.ty) (mean v a) (mean v b)
  | ⟨.Machine op t [a],_,_⟩ => if op = .Cast then mean v a else .int (wordMean op t (mean v a).num 0)
  | ⟨.Machine op t [a,b],_,_⟩ => .int (wordMean op t (mean v a).num (mean v b).num)
  | ⟨.If c a b,_,_⟩ => either (mean v c).yes (mean v a) (mean v b)
  | ⟨.Let x a b,_,_⟩ => mean (v.bind x.id (mean v a)) b
  | ⟨.Field a i,_,_⟩ => ((mean v a).children[i]?).getD .unit
  | ⟨.View a,_,_⟩ => mean v a
  | ⟨.SeqLen a,_,_⟩ => .int (mean v a).children.length
  | ⟨.SeqIndex a i,ty,_⟩ => nth (default p ty) (mean v a).children (mean v i).num
  | ⟨.SeqUpdate a i x,_,_⟩ => .node .list (replace (mean v a).children (mean v i).num (mean v x))
  | ⟨.SeqEmpty,_,_⟩ => .node .list []
  | ⟨.SeqPush a b,_,_⟩ => .node .list ((mean v a).children ++ [mean v b])
  | ⟨.SeqConcat a b,_,_⟩ => .node .list ((mean v a).children ++ (mean v b).children)
  | ⟨.SeqLit xs,_,_⟩ => .node .list (means v xs)
  | ⟨.Array xs,_,_⟩ => .node .list (means v xs)
  | ⟨.Struct _ xs,_,_⟩ => .node .record (means v xs)
  | ⟨.Repeat a n,_,_⟩ => .node .list (List.replicate n (mean v a))
  | ⟨.Some a,_,_⟩ => .node .some [mean v a]
  | ⟨.None,_,_⟩ => .node .none []
  | ⟨.Variant _ k xs,_,_⟩ => .node (.variant k) (means v xs)
  | ⟨.Tag a,_,_⟩ => .int (tagged a.ty (mean v a))
  | ⟨.Forall bs a,_,_⟩ => judged (spread bs v fun w => (mean w a).yes)
  | ⟨.Exists bs a,_,_⟩ => judged (found bs v fun w => (mean w a).yes)
  | ⟨.SeqSubrange a i j,_,_⟩ => .node .list (slice (mean v a).children (mean v i).num (mean v j).num)
  | ⟨.Call i xs,ty,_⟩ => if isBool p ty then judged (Meaning.truth i (means v xs)) else Meaning.value i (means v xs)
  | ⟨.Match a arms,ty,_⟩ => meanArms v ty a.ty (mean v a) arms
  | _ => .unit
/-- The first arm that matches, or the default of the type. -/
noncomputable def meanArms (v : View) (ty on : Ty) (d : Image) : List SpecArm → Image
  | [] => default p ty
  | ⟨pat,a⟩::rest => if final pat rest then mean v a else
      either (Matches on d pat) (mean (v.names p on d pat) a) (meanArms v ty on d rest)
noncomputable def means (v : View) : List Spec → List Image
  | [] => []
  | x::xs => mean v x :: means v xs
/-- `K` for all values of the binders, each in the scope of the earlier ones. -/
noncomputable def spread : List Binder → View → (View → Prop) → Prop
  | [],v,K => K v
  | ⟨i,_,_,some (lo,hi)⟩::bs,v,K =>
    ∀ n : Int, (mean v lo).num ≤ n → n < (mean v hi).num → spread bs (v.bind i (.int n)) K
  | ⟨i,_,ty,none⟩::bs,v,K => ∀ d, Fit p true ty d → spread bs (v.bind i d) K
noncomputable def found : List Binder → View → (View → Prop) → Prop
  | [],v,K => K v
  | ⟨i,_,_,some (lo,hi)⟩::bs,v,K =>
    ∃ n : Int, (mean v lo).num ≤ n ∧ n < (mean v hi).num ∧ found bs (v.bind i (.int n)) K
  | ⟨i,_,ty,none⟩::bs,v,K => ∃ d, Fit p true ty d ∧ found bs (v.bind i d) K
end

/-! Rendering. -/

structure Env where
  cur : List (Option Term)
  old : List (Option Term)
  result : Option Term := none
  bound : List (Nat × Term) := []

def Env.bind (E : Env) (i : Nat) (t : Term) : Env := {E with bound := (i,t) :: E.bound}

/-- The formula variable `x` occurs in no term of the environment. -/
def Env.skips (E : Env) (x : Nat) : Bool :=
  E.cur.all (·.all (·.skips x)) && E.old.all (·.all (·.skips x)) && E.result.all (·.skips x) && E.bound.all (·.2.skips x)

/-- The formula variable of a binder. -/
abbrev named (i : Nat) : Nat := 2*i+1

/-- `∀ x, g → a` or `∃ x, g ∧ a`. -/
def quantified (ex : Bool) (x : Nat) (ty : Ty) (g : List Term) (a : Term) : Term :=
  if ex then .any x ty (g.foldr .and a) else .all x ty (g.foldr .imp a)

/-- `Makoto.Seq.get` in range. -/
def Term.inside (i s : Term) : Term := (Term.int 0 |>.le i).and (i.lt (.len s))

/-- A term of type `Bool` in formula position. -/
def kept (m : Bool) (t : Term) : Term := if m then t.eq .yes else t
/-- A formula in data position. -/
def closed (m : Bool) (t : Term) : Term := if m then t else .test true t

def single : MachineOp → Bool
  | .Cast | .CastWrap | .BitNot => true
  | _ => false

def literal : Spec → Option Int
  | ⟨.Int s,_,_⟩ => s.toInt?
  | _ => none

/-- The number of parts of a struct, or of a variant of an enum. -/
def partsOf (ty : Ty) (k : Nat) : Option Nat :=
  match ty with
  | .Struct i => match p.types[i]? with | some (.Struct d) => some d.fields.length | _ => none
  | .Enum i => match p.types[i]? with
    | some (.Enum d) => if k < d.variants.length then some (Fields d k).length else none
    | _ => none
  | _ => none

def tagTerm (ty : Ty) (a : Term) : Option Term :=
  match ty with
  | .Enum i => some (.tag i a)
  | .Option _ => some (.ite ((Term.isSome a).eq .yes) (.int 1) (.int 0))
  | _ => none

def chain (ts : List Term) : Term := ts.foldr .cons .nil

/-- The default of a type as a term. -/
def blank : Nat → Ty → Option Term
  | 0,_ => none
  | _+1,.Unit => some (.node .Unit .unit .nil)
  | _+1,.Bool => some .no
  | _+1,.Int _ | _+1,.MathInt => some (.int 0)
  | _+1,.Array t n => some (.node (.Array t n) .list .nil)
  | _+1,.Option t => some (.node (.Option t) .none .nil)
  | n+1,.Box t => blank n t
  | n+1,.Struct i => match p.types[i]? with
    | some (.Struct d) => (d.fields.mapM fun f => blank n f.ty).map fun ts => .node (.Struct i) .record (chain ts)
    | _ => none
  | n+1,.Enum i => match p.types[i]? with
    | some (.Enum d) => if d.variants.length = 0 then none else
        (((d.payloads[0]?).getD []).mapM (blank n)).map fun ts => .node (.Enum i) (.variant 0) (chain ts)
    | _ => none
  | _+1,_ => none

/-- `if c then a else b` as a formula or as data. -/
def cond (m : Bool) (c a b : Term) : Term := if m then .and (.imp c a) (.imp (.not c) b) else .ite c a b

/-- Whether a match on the type is a tree of tests. Otherwise it is a `match`
    of Lean. -/
def branching (ty : Ty) : Option Bool :=
  match ty with
  | .Int _ | .MathInt | .Bool => some true
  | .Option _ => some false
  | .Enum i => match p.types[i]? with | some (.Enum d) => some (hasPayloads d) | _ => none
  | _ => none

/-- What follows the last arm. -/
def beyond (m : Bool) (ty : Ty) : Option Term :=
  if m then if ty = .Bool then some (.prop false) else none else blank p 64 ty

/-- The variant and the payload name of an arm in a `match` of Lean. -/
def armOf : Ty → SpecPattern → Option (Nat × Option Binder)
  | .Option _,.Some b | .Option _,.Bind 1 [b] => some (1,b)
  | .Option _,.None | .Option _,.Bind 0 [] => some (0,none)
  | .Enum _,.Variant k => some (k,none)
  | _,_ => none

/-- The payloads of a term under the names of a pattern. -/
def Env.parts (ty : Ty) (k : Nat) (a : Term) : List (Option Binder) → Nat → Env → Env
  | [],_,E => E
  | none::bs,i,E => Env.parts ty k a bs (i+1) E
  | some b::bs,i,E => Env.parts ty k a bs (i+1) (E.bind b.id (.payload ty k i a))

def Env.names (ty : Ty) (a : Term) (pat : SpecPattern) (E : Env) : Env :=
  match variantOf pat with
  | some (k,bs) => E.parts ty k a bs 0
  | none => E

/-- The test of a pattern in a tree. The type has payloads or no variants. -/
def treeTest (ty : Ty) (a : Term) : SpecPattern → Option Term
  | .Int s => match ty with | .Int _ | .MathInt => s.toInt?.map fun n => a.eq (.int n) | _ => none
  | .Bool b => match ty with | .Bool => some (a.eq (if b then .yes else .no)) | _ => none
  | .Variant k | .Bind k _ => match ty with
    | .Enum _ => if branching p ty = some true then variantTest p ty a k else none
    | _ => none
  | _ => none

mutual
/-- `m` asks for a formula, otherwise for data. -/
def render (E : Env) (m : Bool) (e : Spec) : Option Term :=
  if m && !isBool p e.ty then none else
  match e with
  | ⟨.Local l,_,_⟩ => (E.cur[l]?).join.map (kept m)
  | ⟨.Bound i,_,_⟩ => (E.bound.lookup i).map (kept m)
  | ⟨.Result,_,_⟩ => E.result.map (kept m)
  | ⟨.Old a,_,_⟩ => render {E with cur := E.old} m a
  | ⟨.Int s,_,_⟩ => if m then none else s.toInt?.map .int
  | ⟨.Bool b,_,_⟩ => some (if m then .prop b else if b then .yes else .no)
  | ⟨.Unit,_,_⟩ => if m then none else some (.node .Unit .unit .nil)
  | ⟨.IntMin t,_,_⟩ => if m then none else some (.int (low t))
  | ⟨.IntMax t,_,_⟩ => if m then none else some (.int (high t))
  | ⟨.Lift a,_,_⟩ => render E m a
  | ⟨.Not a,_,_⟩ => (render E true a).map fun t => closed m (.not t)
  | ⟨.Neg a,_,_⟩ => if m then none else (render E false a).map .neg
  | ⟨.Binary op a b,_,_⟩ =>
    match op with
    | .Add | .Sub | .Mul | .Div | .Mod => if m then none else do
      return .bin (intOp op) (← render E false a) (← render E false b)
    | .And | .Or | .Implies | .Iff => do
      return closed m (.bin (intOp op) (← render E true a) (← render E true b))
    | .Eq => if isBool p a.ty then do return closed m (.bin .iff (← render E true a) (← render E true b))
      else do return closed m (.bin .eq (← render E false a) (← render E false b))
    | .Ne => if isBool p a.ty then do return closed m (.not (.bin .iff (← render E true a) (← render E true b)))
      else do return closed m (.bin .ne (← render E false a) (← render E false b))
    | .Lt | .Le | .Gt | .Ge => do
      return closed m (.bin (intOp op) (← render E false a) (← render E false b))
  | ⟨.Machine op t [a],_,_⟩ => if m || !single op then none else do
    return wordTerm op t (← render E false a) (.int 0) none
  | ⟨.Machine op t [a,b],_,_⟩ => if m || single op then none else do
    return wordTerm op t (← render E false a) (← render E false b) (count (literal b) t)
  | ⟨.If c a b,_,_⟩ => do
    let c ← render E true c
    let a ← render E m a
    let b ← render E m b
    return if m then .and (.imp c a) (.imp (.not c) b) else .ite c a b
  | ⟨.Let x a b,_,_⟩ => do render (E.bind x.id (← render E false a)) m b
  | ⟨.Field a i,_,_⟩ => match peel a.ty with
    | .Struct j => do
      guard (decide (i < (← partsOf p (.Struct j) 0)))
      return kept m (.field j i (← render E false a))
    | _ => none
  | ⟨.View a,_,_⟩ => if m || (elementOf a.ty).isNone then none else render E false a
  | ⟨.SeqLen a,_,_⟩ => if m || (elementOf a.ty).isNone then none else (render E false a).map .len
  | ⟨.SeqIndex a i,ty,_⟩ => if elementOf a.ty != some ty then none else do
    return kept m (.get ty (← render E false a) (← render E false i))
  | ⟨.SeqUpdate a i x,_,_⟩ => if m || (elementOf a.ty).isNone then none else do
    return .set false (← render E false a) (← render E false i) (← render E false x)
  | ⟨.SeqEmpty,ty,_⟩ => if m || (elementOf ty).isNone then none else some (.node ty .list .nil)
  | ⟨.SeqLit xs,ty,_⟩ => if m || (elementOf ty).isNone then none else (renderAll E xs).map (.node ty .list)
  | ⟨.Array xs,ty,_⟩ => if m || (elementOf ty).isNone then none else (renderAll E xs).map (.node ty .list)
  | ⟨.Struct i xs,_,_⟩ => if m || partsOf p (.Struct i) 0 != some xs.length then none else
    (renderAll E xs).map (.node (.Struct i) .record)
  | ⟨.Repeat a n,_,_⟩ => if m then none else (render E false a).map (.fill n)
  | ⟨.Some a,_,_⟩ => if m then none else do
    return .node (.Option a.ty) .some (.cons (← render E false a) .nil)
  | ⟨.None,ty,_⟩ => if m then none else match ty with
    | .Option t => some (.node (.Option t) .none .nil)
    | _ => none
  | ⟨.Variant i k xs,_,_⟩ => if m || partsOf p (.Enum i) k != some xs.length then none else
    (renderAll E xs).map (.node (.Enum i) (.variant k))
  | ⟨.Tag a,_,_⟩ => if m then none else do tagTerm a.ty (← render E false a)
  | ⟨.Forall bs a,_,_⟩ => (enclose false bs E fun F => render F true a).map (closed m)
  | ⟨.Exists bs a,_,_⟩ => (enclose true bs E fun F => render F true a).map (closed m)
  | ⟨.SeqSubrange a i j,_,_⟩ => if m || (elementOf a.ty).isNone then none else do
    return .part (← render E false a) (← render E false i) (← render E false j)
  | ⟨.Call i xs,ty,_⟩ => do
    let g ← p.specFns[i]?
    guard (decide (g.ret = ty ∧ g.params.length = xs.length))
    let t := Term.app i (← renderAll E xs)
    return if isBool p ty then closed m t else t
  | ⟨.Match a arms,ty,_⟩ => do
    let s ← render E false a
    if ← branching p a.ty then renderTree E m ty a.ty s arms else renderArms E m ty a.ty s arms
  | _ => none
/-- A match as nested conditionals. Payloads are projections. -/
def renderTree (E : Env) (m : Bool) (ty on : Ty) (s : Term) : List SpecArm → Option Term
  | [] => beyond p m ty
  | ⟨pat,a⟩::rest =>
    if final pat rest then if on = .Bool then render E m a else none
    else if wild pat then render E m a
    else do
      let c ← treeTest p on s pat
      return cond m c (← render (E.names on s pat) m a) (← renderTree E m ty on s rest)
/-- A match on an `Option` or an enum without payloads. An arm may name the
    payload. -/
def renderArms (E : Env) (m : Bool) (ty on : Ty) (s : Term) : List SpecArm → Option Term
  | [] => beyond p m ty
  | ⟨pat,a⟩::rest =>
    if final pat rest then none
    else if wild pat then do return .pick on none none s (← render E m a) (← renderArms E m ty on s rest)
    else do
      match ← armOf on pat with
      | (k,none) => return .pick on (some k) none s (← render E m a) (← renderArms E m ty on s rest)
      | (k,some b) =>
        guard (E.skips (named b.id))
        return .pick on (some k) (some (named b.id)) s (← render (E.bind b.id (.var (.bound (named b.id)))) m a)
          (← renderArms E m ty on s rest)
/-- The parts of a literal, as a chain. -/
def renderAll (E : Env) : List Spec → Option Term
  | [] => some .nil
  | x::xs => do return .cons (← render E false x) (← renderAll E xs)
/-- Quantifiers around a formula. The endpoints of a range are in the scope
    of the earlier binders. A binder with a type has its condition as guard. -/
def enclose (ex : Bool) : List Binder → Env → (Env → Option Term) → Option Term
  | [],E,k => k E
  | ⟨i,_,_,some (lo,hi)⟩::bs,E,k => do
    let a ← render E false lo
    let b ← render E false hi
    guard (E.skips (named i) && a.skips (named i) && b.skips (named i))
    let x := Term.var (.bound (named i))
    return quantified ex (named i) .MathInt [(a.le x).and (x.lt b)] (← enclose ex bs (E.bind i x) k)
  | ⟨i,_,ty,none⟩::bs,E,k => do
    guard (E.skips (named i))
    let x := Term.var (.bound (named i))
    let g ← wf p ty x
    return quantified ex (named i) ty g (← enclose ex bs (E.bind i x) k)
end

/-! Definedness. -/

/-- Which binder of the generator a variable is. -/
inductive Role where
  | window (site : Nat)
  | version (l k : Nat) | exit (site : Nat) | reply (site : Nat) | final (site j : Nat) | result | logical (i : Nat) (name : String)
  deriving DecidableEq

structure Var where
  id : Nat
  ty : Ty
  role : Role
  deriving DecidableEq

abbrev Var.name (x : Var) : Name := .free x.id x.ty

/-- The context of a condition: the binders that the expression has opened,
    whose variables start at `base`, and the facts. -/
structure Scope where
  base : Nat
  opened : List Var := []
  facts : List Term

def Scope.assume (S : Scope) (ts : List Term) : Scope := {S with facts := S.facts ++ ts}
def Scope.next (S : Scope) (ty : Ty) : Term := .var (.free (S.base + S.opened.length) ty)
def Scope.open (S : Scope) (i : Nat) (name : String) (ty : Ty) (ts : List Term) : Scope :=
  {S with opened := S.opened ++ [⟨S.base + S.opened.length,ty,.logical i name⟩], facts := S.facts ++ ts}

/-- A claim, with the binders and the facts of its context. -/
structure Duty where
  opened : List Var
  facts : List Term
  claim : Term

def Scope.owe (S : Scope) (claim : Term) : List Duty := [⟨S.opened,S.facts,claim⟩]

/-- The payload types of a variant. -/
def partTypes (ty : Ty) (k : Nat) : Option (List Ty) :=
  match ty with
  | .Option t => if k = 0 then some [] else if k = 1 then some [t] else none
  | .Enum i => match p.types[i]? with
    | some (.Enum d) => if k < d.variants.length then some (Fields d k) else none
    | _ => none
  | _ => none

/-- The test of an arm. A wildcard refuses the tests before it. -/
def armTag (ty : Ty) (a : Term) (before : List Term) : SpecPattern → Option Term
  | .Wildcard => some (.allOf (before.map .not))
  | .Int s => s.toInt?.map fun n => a.eq (.int n)
  | .Bool b => some (a.eq (if b then .yes else .no))
  | .Some _ => variantTest p ty a 1
  | .None => variantTest p ty a 0
  | .Variant k | .Bind k _ => variantTest p ty a k

/-- A pattern opens a binder for every payload that it names. -/
def openParts (ty : Ty) (k : Nat) (a : Term) : List (Option Binder) → Nat → Env → Scope → Option (Env × Scope)
  | [],_,E,S => some (E,S)
  | none::bs,i,E,S => openParts ty k a bs (i+1) E S
  | some b::bs,i,E,S => do
    let t ← (← partTypes p ty k)[i]?
    let v := S.next t
    let same := match ty with
      | .Option _ => a.eq (.node ty .some (.cons v .nil))
      | _ => v.eq (.payload ty k i a)
    openParts ty k a bs (i+1) (E.bind b.id v) (S.open b.id b.name t (same :: (← wf p t v)))

def openArm (ty : Ty) (a : Term) (pat : SpecPattern) (E : Env) (S : Scope) : Option (Env × Scope) :=
  match variantOf pat with
  | some (k,bs) => openParts p ty k a bs 0 E S
  | none => some (E,S)

/-- The fact about the result of a specification function. It may be a sequence. -/
def told (ty : Ty) (a : Term) : Option (List Term) :=
  match ty with
  | .Seq t => do
    let x := Term.var (.bound 0)
    let body ← conds p 64 t 1 (.get t a x)
    let all := Term.forEach 0 .MathInt [.le (.int 0) x,.lt x (.len a)] body
    return if all = .prop true then [] else [all]
  | ty => wf p ty a

/-- The terms of a list of arguments. -/
def Term.unchain : Term → List Term
  | .cons a b => a :: b.unchain
  | _ => []

mutual
/-- The definedness conditions of an expression in evaluation order. A call
    adds what the type of its result says to the facts of what follows. -/
def duties (E : Env) (S : Scope) : Spec → Option (List Duty × Scope)
  | ⟨.Local _,_,_⟩ | ⟨.Bound _,_,_⟩ | ⟨.Result,_,_⟩ | ⟨.Int _,_,_⟩ | ⟨.Bool _,_,_⟩ | ⟨.Unit,_,_⟩
  | ⟨.IntMin _,_,_⟩ | ⟨.IntMax _,_,_⟩ | ⟨.SeqEmpty,_,_⟩ | ⟨.None,_,_⟩ => some ([],S)
  | ⟨.Old a,_,_⟩ => duties {E with cur := E.old} S a
  | ⟨.Lift a,_,_⟩ | ⟨.Not a,_,_⟩ | ⟨.Neg a,_,_⟩ | ⟨.Field a _,_,_⟩ | ⟨.View a,_,_⟩ | ⟨.SeqLen a,_,_⟩
  | ⟨.Repeat a _,_,_⟩ | ⟨.Some a,_,_⟩ | ⟨.Tag a,_,_⟩ => duties E S a
  | ⟨.Binary op a b,_,_⟩ => do
    let (x,S) ← duties E S a
    match op with
    | .And | .Implies => return (x ++ (← duties E (S.assume [← render p E true a]) b).1,S)
    | .Or => return (x ++ (← duties E (S.assume [.not (← render p E true a)]) b).1,S)
    | .Div | .Mod =>
      let (y,S) ← duties E S b
      return (x ++ y ++ S.owe (.ne (← render p E false b) (.int 0)),S)
    | _ =>
      let (y,S) ← duties E S b
      return (x ++ y,S)
  | ⟨.Machine op t [a],_,_⟩ => do
    let (x,S) ← duties E S a
    if op = .Cast then return (x ++ S.owe ((← render p E false a).range t),S) else return (x,S)
  | ⟨.Machine op t [a,b],_,_⟩ => do
    let (x,S) ← duties E S a
    let (y,S) ← duties E S b
    if op = .Shl ∨ op = .ShlWrap ∨ op = .Shr then
      let k ← render p E false b
      let first := S.owe (k.lt (.int (Data.bits t)))
      if op = .Shl then
        return (x ++ y ++ first ++ S.owe ((wordTerm .Shl t (← render p E false a) k (count (literal b) t)).range t),S)
      else return (x ++ y ++ first,S)
    else return (x ++ y,S)
  | ⟨.If c a b,_,_⟩ => do
    let (x,S) ← duties E S c
    let t ← render p E true c
    return (x ++ (← duties E (S.assume [t]) a).1 ++ (← duties E (S.assume [.not t]) b).1,S)
  | ⟨.Let x a b,_,_⟩ => do
    let (one,S) ← duties E S a
    let (two,S) ← duties (E.bind x.id (← render p E false a)) S b
    return (one ++ two,S)
  | ⟨.SeqIndex a i,_,_⟩ => do
    let (x,S) ← duties E S a
    let (y,S) ← duties E S i
    let s ← render p E false a
    return (x ++ y ++ S.owe (.inside (← render p E false i) s),S)
  | ⟨.SeqUpdate a i v,_,_⟩ => do
    let (x,S) ← duties E S a
    let (y,S) ← duties E S i
    let (z,S) ← duties E S v
    let s ← render p E false a
    return (x ++ y ++ z ++ S.owe (.inside (← render p E false i) s),S)
  | ⟨.SeqSubrange a i j,_,_⟩ => do
    let (x,S) ← duties E S a
    let (y,S) ← duties E S i
    let (z,S) ← duties E S j
    let s ← render p E false a
    let lo ← render p E false i
    let hi ← render p E false j
    return (x ++ y ++ z ++ S.owe (.allOf [.le (.int 0) lo,lo.le hi,hi.le (.len s)]),S)
  | ⟨.SeqLit xs,_,_⟩ | ⟨.Array xs,_,_⟩ | ⟨.Struct _ xs,_,_⟩ | ⟨.Variant _ _ xs,_,_⟩ => dutiesAll E S xs
  | ⟨.Call i xs,_,_⟩ => do
    let (ds,S) ← dutiesAll E S xs
    let g ← p.specFns[i]?
    let args ← renderAll p E xs
    let given := (g.params.zip args.unchain).foldl (fun c x => c.set x.1 (some x.2)) (List.replicate g.locals.length none)
    let claims ← g.requires.mapM fun c => render p ⟨given,given,none,[]⟩ true c.prop
    let t := Term.app i args
    return (ds ++ claims.flatMap S.owe,S.assume (← told p g.ret (if isBool p g.ret then .test true t else t)))
  | ⟨.Match a arms,_,_⟩ => do
    let (x,S) ← duties E S a
    return (x ++ (← dutiesArms E S a.ty (← render p E false a) [] arms),S)
  | ⟨.Forall bs a,_,_⟩ | ⟨.Exists bs a,_,_⟩ => do return (← within bs E S fun F T => (duties F T a).map (·.1),S)
  | _ => none
def dutiesAll (E : Env) (S : Scope) : List Spec → Option (List Duty × Scope)
  | [] => some ([],S)
  | x::xs => do
    let (one,S) ← duties E S x
    let (more,S) ← dutiesAll E S xs
    return (one ++ more,S)
/-- Every arm in the context of its test and its payloads. -/
def dutiesArms (E : Env) (S : Scope) (ty : Ty) (s : Term) (before : List Term) : List SpecArm → Option (List Duty)
  | [] => some []
  | ⟨pat,a⟩::rest => do
    let t ← armTag p ty s before pat
    let (F,T) ← openArm p ty s pat E (S.assume [t])
    return (← duties F T a).1 ++ (← dutiesArms E S ty s (before ++ [t]) rest)
/-- A quantifier opens its binders in the context of its body. -/
def within : List Binder → Env → Scope → (Env → Scope → Option (List Duty)) → Option (List Duty)
  | [],E,S,k => k E S
  | ⟨i,name,_,some (lo,hi)⟩::bs,E,S,k => do
    let (x,S) ← duties E S lo
    let (y,S) ← duties E S hi
    let v := S.next .MathInt
    let range := ((← render p E false lo).le v).and (v.lt (← render p E false hi))
    return x ++ y ++ (← within bs (E.bind i v) (S.open i name .MathInt [range]) k)
  | ⟨i,name,ty,none⟩::bs,E,S,k => do
    let v := S.next ty
    within bs (E.bind i v) (S.open i name ty (← wf p ty v)) k
end

def defined (E : Env) (S : Scope) (e : Spec) : Option (List Duty) := (duties p E S e).map (·.1)
end

/-! The two agree. -/

variable {p : Program} {ρ : Valuation} {t : IntTy} {a b x y : Term} {m : Bool} {d : Image}

theorem wrapped (t : IntTy) (n : Int) : wrap (Data.signed t) (Data.bits t) n =
    if Data.signed t then (n + 2^(Data.bits t - 1)) % 2^Data.bits t - 2^(Data.bits t - 1) else n % 2^Data.bits t := by
  cases t <;> simp only [wrap,Data.signed,Data.bits,Bool.false_eq_true,if_false,if_true,true_and,false_and,
    Nat.reduceSub,Int.reducePow] <;> (try split) <;> omega

theorem wrapVal : (a.wrap t).val p ρ = .int (wrap (Data.signed t) (Data.bits t) (a.val p ρ).num) := by
  rw [wrapped]; unfold Term.wrap
  split <;> simp [numeric]

theorem powerVal {k : Option Nat} (known : ∀ c, k = some c → (b.val p ρ).num = c) :
    (power b k).val p ρ = .int (2^(b.val p ρ).num.toNat) := by
  cases k with
  | none => rfl
  | some c => simp [power,known c rfl]

theorem wordVal {op : MachineOp} {k : Option Nat} (known : ∀ c, k = some c → (b.val p ρ).num = c)
    (plain : op ≠ .Cast) :
    (wordTerm op t a b k).val p ρ = .int (wordMean op t (a.val p ρ).num (b.val p ρ).num) := by
  have one := powerVal known
  cases op <;> simp only [wordTerm,wordMean,wrapVal]
  case Cast => exact (plain rfl).elim
  case BitNot => split <;> simp [numeric]
  case BitAnd | BitOr | BitXor =>
    simp only [Term.valWord,bitwise,wordBits]
    exact congrArg Image.int (ofWord _ _ (by simp)).symm
  all_goals simp [numeric,one]

@[simp] theorem yesVal : Term.yes.val p ρ = .bool true := rfl
@[simp] theorem noVal : Term.no.val p ρ = .bool false := rfl

/-- The terms of an environment have the values of a view. -/
structure Shows (p : Program) (ρ : Valuation) (E : Env) (v : View) : Prop where
  cur : ∀ (l : Nat) t, E.cur[l]? = some (some t) → t.val p ρ = v.cur l
  old : ∀ (l : Nat) t, E.old[l]? = some (some t) → t.val p ρ = v.old l
  result : ∀ t, E.result = some t → t.val p ρ = v.result
  bound : ∀ i t, E.bound.lookup i = some t → t.val p ρ = v.bound i

theorem Shows.bind {E : Env} {v : View} (h : Shows p ρ E v) (i : Nat) : Shows p ρ (E.bind i a) (v.bind i (a.val p ρ)) := by
  refine ⟨h.cur,h.old,h.result,fun j t ok => ?_⟩
  simp only [Env.bind,List.lookup_cons] at ok
  simp only [View.bind]
  split at ok
  · rename_i eq; rw [if_pos (by simpa using eq)]; cases ok; rfl
  · rename_i ne; rw [if_neg (by simpa using ne)]; exact h.bound j t ok

/-- What `render` promises for one expression. -/
def Right (p : Program) (ρ : Valuation) (m : Bool) (t : Term) (d : Image) : Prop :=
  if m then t.holds p ρ ↔ d.yes else t.val p ρ = d

theorem rightStored (h : a.val p ρ = d) : Right p ρ m (kept m a) d := by
  cases m
  · exact h
  · simp only [Right,kept,if_true,Term.holdsEq,h]; rfl

theorem rightClosed {P : Prop} (h : a.holds p ρ ↔ P) : Right p ρ m (closed m a) (judged P) := by
  cases m
  · simp only [Right,closed,Bool.false_eq_true,if_false,Term.valTest]; rw [propext h]
  · simpa [Right,closed,judgedYes] using h

theorem counted' {b : Spec} {c : Nat} (known : count (literal b) t = some c) (v : View) : (mean p v b).num = c := by
  simp only [count,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,Option.some.injEq] at known
  obtain ⟨k,lit,_,low,rfl⟩ := known
  unfold literal at lit
  split at lit <;> try contradiction
  simp only [mean,lit,Option.getD_some,Image.numInt]; omega

theorem Shows.under {E : Env} {v : View} {x : Nat} (h : Shows p ρ E v) (skip : E.skips x = true) :
    Shows p (ρ.with (.bound x) d) E v := by
  simp only [Env.skips,Bool.and_eq_true,List.all_eq_true] at skip
  obtain ⟨⟨⟨one,two⟩,three⟩,four⟩ := skip
  have same : ∀ {t : Term}, t.skips x = true → t.val p (ρ.with (.bound x) d) = t.val p ρ := fun ok =>
    Term.apartVal ok (by simp)
  refine ⟨fun l t at' => ?_,fun l t at' => ?_,fun t eq => ?_,fun i t eq => ?_⟩
  · rw [same (by simpa using one _ (List.mem_of_getElem? at'))]; exact h.cur l t at'
  · rw [same (by simpa using two _ (List.mem_of_getElem? at'))]; exact h.old l t at'
  · rw [same (by simpa [eq] using three)]; exact h.result t eq
  · have : (i,t) ∈ E.bound := by
      revert eq
      induction E.bound with
      | nil => simp
      | cons y ys ih =>
        obtain ⟨j,u⟩ := y
        simp only [List.lookup_cons]
        split
        · rename_i e; intro eq; cases eq; rw [show i = j by simpa using e]; exact .head _
        · intro eq; exact .tail _ (ih eq)
    rw [same (four _ this)]; exact h.bound i t eq

theorem tagVal {ty : Ty} {t : Term} (known : tagTerm ty a = some t) : t.val p ρ = .int (tagged ty (a.val p ρ)) := by
  cases ty <;> simp only [tagTerm,Option.some.injEq,reduceCtorEq] at known <;> subst known
  · rw [Term.valIte]
    simp only [Term.holdsEq,Term.valIsSome,yesVal,Term.valInt,tagged]
    split <;> rename_i h <;> split at h <;> simp_all
  · simp [tagged]

theorem quantifiedHolds {x : Nat} {ty : Ty} {g : List Term} {ex : Bool} : (quantified ex x ty g a).holds p ρ ↔
    if ex then ∃ d, Fit p false ty d ∧ (∀ t ∈ g, t.holds p (ρ.with (.bound x) d)) ∧ a.holds p (ρ.with (.bound x) d)
    else ∀ d, Fit p false ty d → (∀ t ∈ g, t.holds p (ρ.with (.bound x) d)) → a.holds p (ρ.with (.bound x) d) := by
  have conj : ∀ (g : List Term) (ρ : Valuation), (g.foldr .and a).holds p ρ ↔ (∀ t ∈ g, t.holds p ρ) ∧ a.holds p ρ := by
    intro g ρ
    induction g with
    | nil => simp
    | cons t g ih => simp only [List.foldr_cons,Term.holdsAnd,ih,List.mem_cons,forall_eq_or_imp,and_assoc]
  cases ex <;> simp [quantified,chained,conj]

/-- What the body of a quantifier owes for its rendering. -/
def Owes (p : Program) (k : Env → Option Term) (K : View → Prop) : Prop :=
  ∀ {ρ : Valuation} {E : Env} {v : View} {t : Term}, Shows p ρ E v → k E = some t → (t.holds p ρ ↔ K v)

/-! Matches. -/

theorem chainVal (ts : List Term) : ((chain ts).val p ρ).children = ts.map (·.val p ρ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [chain,List.foldr_cons,Term.valCons,Image.childrenNode,List.map_cons,List.cons.injEq,true_and]; exact ih

theorem mapped {α : Type} {f : α → Option Term} {g : α → Option Image} : ∀ {xs : List α} {ts : List Term},
    (∀ x ∈ xs, ∀ t, f x = some t → g x = some (t.val p ρ)) → xs.mapM f = some ts → xs.mapM g = some (ts.map (·.val p ρ))
  | [],_,_,ok => by simp only [List.mapM_nil,Option.pure_def,Option.some.injEq] at ok; subst ok; rfl
  | x::xs,_,all,ok => by
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok ⊢
    obtain ⟨t,one,ts,more,rfl⟩ := ok
    exact ⟨_,all x (.head _) t one,_,mapped (fun y m => all y (.tail _ m)) more,rfl⟩

theorem blankVal : ∀ {n : Nat} {ty : Ty} {t : Term}, blank p n ty = some t → zero p n ty = some (t.val p ρ)
  | 0,_,_,ok => by simp [blank] at ok
  | n+1,ty,t,ok => by
    cases ty <;> simp only [blank,Option.some.injEq,reduceCtorEq] at ok
    case Box u => simp only [zero]; exact blankVal ok
    case Struct i =>
      simp only [zero]
      split at ok <;> try contradiction
      rename_i d found
      simp only [found,Option.map_eq_some_iff] at ok ⊢
      obtain ⟨ts,all,rfl⟩ := ok
      exact ⟨_,mapped (fun x _ t ok => blankVal ok) all,by rw [Term.valNode,chainVal]⟩
    case Enum i =>
      simp only [zero]
      split at ok <;> try contradiction
      rename_i d found
      split at ok; contradiction
      rename_i some'
      simp only [found,if_neg some',Option.map_eq_some_iff] at ok ⊢
      obtain ⟨ts,all,rfl⟩ := ok
      exact ⟨_,mapped (fun x _ t ok => blankVal ok) all,by rw [Term.valNode,chainVal]⟩
    all_goals subst ok; simp [zero]

theorem beyondRight {ty : Ty} {t : Term} (ok : beyond p m ty = some t) : Right p ρ m t (default p ty) := by
  cases m <;> simp only [beyond,Bool.false_eq_true,if_false,if_true] at ok
  · simp only [Right,Bool.false_eq_true,if_false]
    rw [default,blankVal (ρ := ρ) ok]; rfl
  · split at ok <;> try contradiction
    rename_i eq; subst eq; cases ok
    simp [Right,default,zero,Image.yes]

theorem condRight {P : Prop} {c : Term} {e g : Image} (test : c.holds p ρ ↔ P) (yes : Right p ρ m a e) (no : Right p ρ m b g) :
    Right p ρ m (cond m c a b) (either P e g) := by
  cases m <;> simp only [Right,cond,either,Bool.false_eq_true,if_false,if_true] at *
  · rw [Term.valIte]
    by_cases h : P
    · rw [if_pos (test.mpr h),if_pos h,yes]
    · rw [if_neg (mt test.mp h),if_neg h,no]
  · by_cases h : P <;> simp [h,test,yes,no]

theorem treeRight {ty : Ty} {pat : SpecPattern} {c : Term} (ok : treeTest p ty a pat = some c) :
    c.holds p ρ ↔ Matches ty (a.val p ρ) pat := by
  have tag : ∀ {ty : Ty} {k : Nat}, (match ty with
      | .Enum _ => if branching p ty = some true then variantTest p ty a k else none
      | _ => none) = some c → (c.holds p ρ ↔ tagged ty (a.val p ρ) = k) := by
    intro ty k ok
    split at ok <;> try contradiction
    rename_i i
    split at ok <;> try contradiction
    rename_i tree
    simp only [branching] at tree
    simp only [variantTest] at ok
    split at tree <;> try contradiction
    rename_i d found
    simp only [found,Option.some.injEq] at tree ok
    split at ok <;> try contradiction
    cases ok
    simp only [Term.holdsEq,Term.valTag,Term.valInt,tagged]
    exact ⟨fun h => by have := congrArg Image.num h; simp only [Image.numInt] at this; exact_mod_cast this,fun h => by rw [h]⟩
  cases pat <;> simp only [treeTest,reduceCtorEq] at ok <;> simp only [Matches]
  case Int s =>
    split at ok <;> try contradiction
    all_goals
      simp only [Option.map_eq_some_iff] at ok
      obtain ⟨n,eq,rfl⟩ := ok
      simp [eq]
  case Bool b =>
    split at ok <;> try contradiction
    cases ok; cases b <;> simp
  case Variant k => exact tag ok
  case Bind k bs => exact tag ok

theorem Shows.parts {ty : Ty} {k : Nat} : ∀ (bs : List (Option Binder)) (i : Nat) {E : Env} {v : View}, Shows p ρ E v →
    Shows p ρ (E.parts ty k a bs i) (v.parts p ty k (a.val p ρ) bs i)
  | [],_,_,_,h => h
  | none::bs,i,_,_,h => Shows.parts bs (i+1) h
  | some b::bs,i,_,_,h => Shows.parts bs (i+1) (h.bind (a := .payload ty k i a) b.id)

theorem Shows.names {ty : Ty} {E : Env} {v : View} (h : Shows p ρ E v) (pat : SpecPattern) :
    Shows p ρ (E.names ty a pat) (v.names p ty (a.val p ρ) pat) := by
  simp only [Env.names,View.names]
  split
  · exact h.parts _ _
  · exact h

theorem armMatches {ty : Ty} {pat : SpecPattern} {k : Nat} {b : Option Binder} (ok : armOf ty pat = some (k,b)) :
    (Matches ty d pat ↔ tagged ty d = k) ∧ ∀ v : View, v.names p ty d pat =
      match b with | none => v | some b => v.bind b.id (inside p ty 1 0 d) := by
  unfold armOf at ok
  split at ok <;> try contradiction
  all_goals cases ok
  all_goals refine ⟨Iff.rfl,fun v => ?_⟩
  all_goals first | rfl | (split <;> rfl)

theorem pickRight {P : Prop} {ty : Ty} {k x : Option Nat} {s : Term} {e g : Image}
    (test : P ↔ k.all (tagged ty (s.val p ρ) == ·) = true) (yes : Right p (ρ.opened p ty x (s.val p ρ)) m a e)
    (no : Right p ρ m b g) : Right p ρ m (.pick ty k x s a b) (either P e g) := by
  cases m <;> simp only [Right,either,Bool.false_eq_true,if_false,if_true] at *
  · rw [Term.valPick]
    by_cases h : P
    · rw [if_pos (test.mp h),if_pos h,yes]
    · rw [if_neg (mt test.mpr h),if_neg h,no]
  · rw [Term.holdsPick]
    by_cases h : P
    · rw [if_pos (test.mp h),if_pos h,yes]
    · rw [if_neg (mt test.mpr h),if_neg h,no]

theorem wildcard {pat : SpecPattern} (h : wild pat = true) : pat = .Wildcard := by cases pat <;> simp [wild] at h ⊢

section
local macro "open_render" h:ident : tactic =>
  `(tactic| (simp only [render] at $h:ident; split at $h:ident; contradiction))
local macro "parts" h:ident : tactic =>
  `(tactic| simp only [Option.map_eq_some_iff,Option.join_eq_some_iff,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at $h:ident)
mutual
theorem renders : ∀ (e : Spec) {ρ : Valuation} {E : Env} {v : View} {m : Bool} {t : Term}, Shows p ρ E v →
    render p E m e = some t → Right p ρ m t (mean p v e)
  | ⟨.Local l,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; parts ok
    obtain ⟨u,at',rfl⟩ := ok
    exact rightStored (h.cur l u at')
  | ⟨.Bound i,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; parts ok
    obtain ⟨u,at',rfl⟩ := ok
    exact rightStored (h.bound i u at')
  | ⟨.Result,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; parts ok
    obtain ⟨u,at',rfl⟩ := ok
    exact rightStored (h.result u at')
  | ⟨.Old a,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok
    simp only [mean]
    exact renders a (E := {E with cur := E.old}) (v := {v with cur := v.old}) ⟨h.old,h.old,h.result,h.bound⟩ ok
  | ⟨.Int s,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    parts ok
    obtain ⟨n,eq,rfl⟩ := ok
    cases m <;> simp_all [Right,mean]
  | ⟨.Bool b,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; parts ok
    subst ok
    cases m <;> cases b <;> simp [Right,mean,Image.yes]
  | ⟨.Unit,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    parts ok; subst ok
    cases m <;> simp_all [Right,mean,Image.children]
  | ⟨.IntMin i,ty,sp⟩, ρ,E,v,m,t,h,ok | ⟨.IntMax i,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    parts ok; subst ok
    cases m <;> simp_all [Right,mean]
  | ⟨.Lift a,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok
    simp only [mean]
    exact renders a h ok
  | ⟨.Not a,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; parts ok
    obtain ⟨u,eq,rfl⟩ := ok
    simp only [mean]
    exact rightClosed (not_congr (renders a h eq))
  | ⟨.Neg a,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    parts ok
    obtain ⟨u,eq,rfl⟩ := ok
    have one : u.val p ρ = _ := renders a h eq
    cases m <;> simp_all [Right,mean]
  | ⟨.Binary op a b,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok
    have pa := fun u ok => renders a (E := E) (v := v) (m := true) (t := u) h ok
    have pb := fun u ok => renders b (E := E) (v := v) (m := true) (t := u) h ok
    have da := fun u ok => renders a (E := E) (v := v) (m := false) (t := u) h ok
    have db := fun u ok => renders b (E := E) (v := v) (m := false) (t := u) h ok
    simp only [Right,if_true,Bool.false_eq_true,if_false] at pa pb da db
    simp only [mean,meanBinary]
    cases op <;> simp only at ok ⊢
    case Add | Sub | Mul | Div | Mod =>
      split at ok; contradiction
      parts ok
      obtain ⟨x,ex,y,ey,rfl⟩ := ok
      cases m <;> simp_all [Right,intOp]
    case And | Or | Implies | Iff =>
      parts ok
      obtain ⟨x,ex,y,ey,rfl⟩ := ok
      exact rightClosed (by simp [intOp,pa x ex,pb y ey])
    case Lt | Le | Gt | Ge =>
      parts ok
      obtain ⟨x,ex,y,ey,rfl⟩ := ok
      exact rightClosed (by simp [intOp,da x ex,db y ey,compared])
    case Eq | Ne =>
      split at ok <;> rename_i bool <;> parts ok <;> obtain ⟨x,ex,y,ey,rfl⟩ := ok <;>
        exact rightClosed (by simp_all)
  | ⟨.Machine op i [a],ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    rename_i both
    parts ok
    obtain ⟨u,eq,rfl⟩ := ok
    have one : u.val p ρ = _ := renders a h eq
    simp only [mean]
    cases m
    · simp only [Right,Bool.false_eq_true,if_false]
      by_cases plain : op = .Cast
      · subst plain; exact one
      · rw [wordVal (by simp) plain,one,if_neg plain]; rfl
    · simp at both
  | ⟨.Machine op i [a,b],ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    rename_i both
    parts ok
    obtain ⟨u,eq,w,eq',rfl⟩ := ok
    have one : u.val p ρ = _ := renders a h eq
    have two : w.val p ρ = _ := renders b h eq'
    simp only [mean]
    cases m
    · simp only [Right,Bool.false_eq_true,if_false]
      rw [wordVal (fun c known => by rw [two]; exact counted' known v) (by rintro rfl; simp [single] at both),one,two]
    · simp at both
  | ⟨.If c a b,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; parts ok
    obtain ⟨x,ex,y,ey,z,ez,rfl⟩ := ok
    have one := renders c h ex
    have two := renders a h ey
    have three := renders b h ez
    simp only [Right,if_true] at one
    simp only [mean,either]
    cases m
    · simp only [Right,Bool.false_eq_true,if_false] at *
      rw [Term.valIte]
      by_cases yes : x.holds p ρ
      · rw [if_pos yes,if_pos (one.mp yes),two]
      · rw [if_neg yes,if_neg (fun h => yes (one.mpr h)),three]
    · simp only [Right,if_true] at *
      by_cases yes : x.holds p ρ
      · rw [if_pos (one.mp yes)]; simp [yes,two]
      · rw [if_neg (fun h => yes (one.mpr h))]; simp [yes,three]
  | ⟨.Let x a b,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; parts ok
    obtain ⟨u,eq,ok⟩ := ok
    have one : u.val p ρ = _ := renders a h eq
    simp only [mean]
    rw [← one]
    exact renders b (h.bind x.id) ok
  | ⟨.Machine op i [],ty,sp⟩, ρ,E,v,m,t,h,ok | ⟨.Machine op i (_::_::_::_),ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; contradiction
  | ⟨.Field a i,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok
    split at ok <;> try contradiction
    parts ok
    obtain ⟨_,_,_,_,u,eq,rfl⟩ := ok
    have one : u.val p ρ = _ := renders a h eq
    simp only [mean]
    exact rightStored (by rw [Term.valField,one])
  | ⟨.View a,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    rename_i plain
    have one : t.val p ρ = _ := renders a h ok
    cases m <;> simp_all [Right,mean]
  | ⟨.SeqLen a,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    rename_i plain; parts ok
    obtain ⟨u,eq,rfl⟩ := ok
    have one : u.val p ρ = _ := renders a h eq
    cases m <;> simp_all [Right,mean]
  | ⟨.SeqIndex a i,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    parts ok
    obtain ⟨u,eq,w,eq',rfl⟩ := ok
    have one : u.val p ρ = _ := renders a h eq
    have two : w.val p ρ = _ := renders i h eq'
    simp only [mean]
    exact rightStored (by rw [Term.valGet,one,two])
  | ⟨.SeqUpdate a i x,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    rename_i plain; parts ok
    obtain ⟨u,eq,w,eq',z,eq'',rfl⟩ := ok
    have one : u.val p ρ = _ := renders a h eq
    have two : w.val p ρ = _ := renders i h eq'
    have three : z.val p ρ = _ := renders x h eq''
    cases m <;> simp_all [Right,mean]
  | ⟨.SeqEmpty,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    rename_i plain; parts ok
    subst ok
    cases m <;> simp_all [Right,mean]
  | ⟨.SeqLit xs,ty,sp⟩, ρ,E,v,m,t,h,ok | ⟨.Array xs,ty,sp⟩, ρ,E,v,m,t,h,ok | ⟨.Struct i xs,ty,sp⟩, ρ,E,v,m,t,h,ok
  | ⟨.Variant i k xs,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    rename_i plain; parts ok
    obtain ⟨u,eq,rfl⟩ := ok
    have one := rendersAll xs h eq
    cases m <;> simp_all [Right,mean]
  | ⟨.Repeat a n,ty,sp⟩, ρ,E,v,m,t,h,ok | ⟨.Some a,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    rename_i plain; parts ok
    obtain ⟨u,eq,rfl⟩ := ok
    have one : u.val p ρ = _ := renders a h eq
    cases m <;> simp_all [Right,mean]
  | ⟨.None,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    split at ok <;> try contradiction
    parts ok
    subst ok
    cases m <;> simp_all [Right,mean]
  | ⟨.Tag a,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    rename_i plain; parts ok
    obtain ⟨u,eq,ok⟩ := ok
    have one : u.val p ρ = _ := renders a h eq
    have two := tagVal (p := p) (ρ := ρ) ok
    cases m <;> simp_all [Right,mean]
  | ⟨.Forall bs a,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; parts ok
    obtain ⟨u,eq,rfl⟩ := ok
    simp only [mean]
    refine rightClosed ?_
    have := encloses false bs (k := fun F => render p F true a) (K := fun w => (mean p w a).yes) h
      (fun h ok => renders a h ok) eq
    simpa using this
  | ⟨.Exists bs a,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; parts ok
    obtain ⟨u,eq,rfl⟩ := ok
    simp only [mean]
    refine rightClosed ?_
    have := encloses true bs (k := fun F => render p F true a) (K := fun w => (mean p w a).yes) h
      (fun h ok => renders a h ok) eq
    simpa using this
  | ⟨.SeqSubrange a i j,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; split at ok; contradiction
    rename_i plain; parts ok
    obtain ⟨u,eq,w,eq',z,eq'',rfl⟩ := ok
    have one : u.val p ρ = _ := renders a h eq
    have two : w.val p ρ = _ := renders i h eq'
    have three : z.val p ρ = _ := renders j h eq''
    cases m <;> simp_all [Right,mean]
  | ⟨.Call i xs,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; rename_i plain; parts ok
    obtain ⟨g,_,_,_,u,eq,rfl⟩ := ok
    have one := rendersAll xs h eq
    simp only [mean]
    by_cases b : isBool p ty = true
    · rw [if_pos b,if_pos b]; exact rightClosed (by rw [Term.holdsApp,one])
    · rw [if_neg b,if_neg b]
      cases m
      · simp only [Right,Bool.false_eq_true,if_false]; rw [Term.valApp,one]
      · simp [b] at plain
  | ⟨.Match a arms,ty,sp⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; parts ok
    obtain ⟨s,es,b,eb,ok⟩ := ok
    have one : s.val p ρ = _ := renders a h es
    simp only [mean]; rw [← one]
    split at ok
    · exact rendersTree arms h ok
    · exact rendersArms arms h ok
  | ⟨.SelfValue,_,_⟩, ρ,E,v,m,t,h,ok | ⟨.Coerce _,_,_⟩, ρ,E,v,m,t,h,ok
  | ⟨.SeqPush _ _,_,_⟩, ρ,E,v,m,t,h,ok | ⟨.SeqConcat _ _,_,_⟩, ρ,E,v,m,t,h,ok
  | ⟨.MapEmpty,_,_⟩, ρ,E,v,m,t,h,ok | ⟨.MapInsert _ _ _,_,_⟩, ρ,E,v,m,t,h,ok
  | ⟨.MapRemove _ _,_,_⟩, ρ,E,v,m,t,h,ok | ⟨.MapGet _ _,_,_⟩, ρ,E,v,m,t,h,ok | ⟨.MapDom _,_,_⟩, ρ,E,v,m,t,h,ok
  | ⟨.SetEmpty,_,_⟩, ρ,E,v,m,t,h,ok | ⟨.SetInsert _ _,_,_⟩, ρ,E,v,m,t,h,ok | ⟨.SetRemove _ _,_,_⟩, ρ,E,v,m,t,h,ok
  | ⟨.SetContains _ _,_,_⟩, ρ,E,v,m,t,h,ok | ⟨.SetLen _,_,_⟩, ρ,E,v,m,t,h,ok | ⟨.Capacity _,_,_⟩, ρ,E,v,m,t,h,ok => by
    open_render ok; contradiction
theorem rendersAll : ∀ (xs : List Spec) {ρ : Valuation} {E : Env} {v : View} {t : Term}, Shows p ρ E v →
    renderAll p E xs = some t → (t.val p ρ).children = means p v xs
  | [], ρ,E,v,t,h,ok => by
    simp only [renderAll,Option.some.injEq] at ok
    subst ok; simp [means]
  | x::xs, ρ,E,v,t,h,ok => by
    simp only [renderAll] at ok; parts ok
    obtain ⟨u,eq,w,rest,rfl⟩ := ok
    have one : u.val p ρ = _ := renders x h eq
    simp [means,one,rendersAll xs h rest]
theorem rendersTree : ∀ (arms : List SpecArm) {ρ : Valuation} {E : Env} {v : View} {m : Bool} {s t : Term} {ty on : Ty},
    Shows p ρ E v → renderTree p E m ty on s arms = some t → Right p ρ m t (meanArms p v ty on (s.val p ρ) arms)
  | [], ρ,E,v,m,s,t,ty,on,h,ok => by
    simp only [renderTree] at ok; simp only [meanArms]; exact beyondRight ok
  | ⟨pat,a⟩::rest, ρ,E,v,m,s,t,ty,on,h,ok => by
    simp only [renderTree] at ok; simp only [meanArms]
    by_cases f : final pat rest = true
    · rw [if_pos f] at ok ⊢
      split at ok <;> try contradiction
      exact renders a h ok
    rw [if_neg f] at ok ⊢
    by_cases w : wild pat = true
    · rw [if_pos w] at ok
      have one := renders a h ok
      rw [wildcard w]
      simpa [either,Matches,View.names,variantOf] using one
    · rw [if_neg w] at ok; parts ok
      obtain ⟨c,ec,x,ex,y,ey,rfl⟩ := ok
      exact condRight (treeRight ec) (renders a (h.names pat) ex) (rendersTree rest h ey)
theorem rendersArms : ∀ (arms : List SpecArm) {ρ : Valuation} {E : Env} {v : View} {m : Bool} {s t : Term} {ty on : Ty},
    Shows p ρ E v → renderArms p E m ty on s arms = some t → Right p ρ m t (meanArms p v ty on (s.val p ρ) arms)
  | [], ρ,E,v,m,s,t,ty,on,h,ok => by
    simp only [renderArms] at ok; simp only [meanArms]; exact beyondRight ok
  | ⟨pat,a⟩::rest, ρ,E,v,m,s,t,ty,on,h,ok => by
    simp only [renderArms] at ok; simp only [meanArms]
    by_cases f : final pat rest = true
    · rw [if_pos f] at ok; contradiction
    rw [if_neg f] at ok ⊢
    by_cases w : wild pat = true
    · rw [if_pos w] at ok; parts ok
      obtain ⟨x,ex,y,ey,rfl⟩ := ok
      have one := renders a h ex
      have two := rendersArms rest h ey
      rw [wildcard w]
      exact pickRight (by simp [Matches]) (by simpa [View.names,variantOf,Valuation.opened] using one) two
    · rw [if_neg w] at ok; parts ok
      obtain ⟨⟨k,b⟩,eb,ok⟩ := ok
      have ⟨test,names⟩ := armMatches (p := p) (d := s.val p ρ) eb
      rw [names]
      cases b with
      | none =>
        parts ok
        obtain ⟨x,ex,y,ey,rfl⟩ := ok
        exact pickRight (by simp [test]) (renders a h ex) (rendersArms rest h ey)
      | some b =>
        simp only [Option.bind_eq_some_iff,Static.guarded,Option.some.injEq] at ok
        obtain ⟨_,skip,x,ex,y,ey,rfl⟩ := ok
        have shown := (h.under (d := inside p on 1 0 (s.val p ρ)) skip).bind (a := .var (.bound (named b.id))) b.id
        rw [Term.valVar,Valuation.same] at shown
        exact pickRight (by simp [test]) (renders a shown ex) (rendersArms rest h ey)
theorem encloses (ex : Bool) : ∀ (bs : List Binder) {ρ : Valuation} {E : Env} {v : View} {k : Env → Option Term}
    {K : View → Prop} {t : Term}, Shows p ρ E v → Owes p k K → enclose p ex bs E k = some t →
    (t.holds p ρ ↔ if ex then found p bs v K else spread p bs v K)
  | [], ρ,E,v,k,K,t,h,body,ok => by
    simp only [enclose] at ok
    rw [body h ok]; simp [found,spread]
  | ⟨i,name,ty,some (lo,hi)⟩::bs, ρ,E,v,k,K,t,h,body,ok => by
    simp only [enclose,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Bool.and_eq_true,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨a,ea,b,eb,_,⟨⟨skip,sa⟩,sb⟩,u,rest,rfl⟩ := ok
    have one : a.val p ρ = _ := renders lo h ea
    have two : b.val p ρ = _ := renders hi h eb
    have inner : ∀ n : Int, u.holds p (ρ.with (.bound (named i)) (.int n)) ↔
        if ex then found p bs (v.bind i (.int n)) K else spread p bs (v.bind i (.int n)) K := by
      intro n
      have shown := (h.under (d := .int n) skip).bind (a := .var (.bound (named i))) i
      rw [Term.valVar,Valuation.same] at shown
      exact encloses ex bs shown body rest
    have bounds : ∀ n : Int, (∀ t ∈ [(a.le (.var (.bound (named i)))).and ((Term.var (.bound (named i))).lt b)],
        t.holds p (ρ.with (.bound (named i)) (.int n))) ↔ (mean p v lo).num ≤ n ∧ n < (mean p v hi).num := by
      intro n
      have sa := Term.apartVal (p := p) (ρ := ρ) (x := named i) (d := .int n) sa (by simp)
      have sb := Term.apartVal (p := p) (ρ := ρ) (x := named i) (d := .int n) sb (by simp)
      simp only [List.mem_singleton,forall_eq,Term.holdsAnd,Term.holdsLe,Term.holdsLt,sa,sb,one,two,Term.valVar,
        Valuation.same,Image.numInt]
    rw [quantifiedHolds]
    cases ex
    · simp only [Bool.false_eq_true,if_false,spread] at inner ⊢
      constructor
      · intro all n low high
        exact (inner n).mp (all _ .math ((bounds n).mpr ⟨low,high⟩))
      · intro all d fit
        cases fit with | @math n => exact fun g => (inner n).mpr (all n ((bounds n).mp g).1 ((bounds n).mp g).2)
    · simp only [if_true,found] at inner ⊢
      constructor
      · rintro ⟨d,fit,g,yes⟩
        cases fit with | @math n => exact ⟨n,((bounds n).mp g).1,((bounds n).mp g).2,(inner n).mp yes⟩
      · rintro ⟨n,low,high,yes⟩
        exact ⟨_,.math,(bounds n).mpr ⟨low,high⟩,(inner n).mpr yes⟩
  | ⟨i,name,ty,none⟩::bs, ρ,E,v,k,K,t,h,body,ok => by
    simp only [enclose,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,skip,g,cond,u,rest,rfl⟩ := ok
    have inner : ∀ d, u.holds p (ρ.with (.bound (named i)) d) ↔
        if ex then found p bs (v.bind i d) K else spread p bs (v.bind i d) K := by
      intro d
      have shown := (h.under (d := d) skip).bind (a := .var (.bound (named i))) i
      rw [Term.valVar,Valuation.same] at shown
      exact encloses ex bs shown body rest
    have bounds : ∀ d, Fit p false ty d → ((∀ t ∈ g, t.holds p (ρ.with (.bound (named i)) d)) ↔ Fit p true ty d) := by
      intro d fit
      have := wfRight (ρ := ρ.with (.bound (named i)) d) cond (by simp [Term.only]) (by simpa using fit)
      simpa using this
    rw [quantifiedHolds]
    cases ex
    · simp only [Bool.false_eq_true,if_false,spread] at inner ⊢
      exact ⟨fun all d fit => (inner d).mp (all d fit.loose ((bounds d fit.loose).mpr fit)),
        fun all d fit g => (inner d).mpr (all d ((bounds d fit).mp g))⟩
    · simp only [if_true,found] at inner ⊢
      exact ⟨fun ⟨d,fit,g,yes⟩ => ⟨d,(bounds d fit).mp g,(inner d).mp yes⟩,
        fun ⟨d,fit,yes⟩ => ⟨d,fit.loose,(bounds d fit.loose).mpr fit,(inner d).mpr yes⟩⟩
end
end

#print axioms wrapped
#print axioms wordVal
#print axioms renders
end Makoto.S1.Raw.Full.Goal
