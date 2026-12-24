import FlowDecode
import FlowJoin

/-! Direct execution of a loop-free, mixed-width integer fragment of decoded
Core. The computation uses concrete slots. It never reads a binder, a proof
obligation or the symbolic store. Mathematical lifts preserve their input. -/
namespace Makoto.S1.CoreVC
open Bridge
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

inductive Scalar where
  | num (ty : Schema.IntTy)
  | flag
  deriving DecidableEq

def scalar : Schema.Ty → Option Scalar
  | .Int k => some (.num k)
  | .Bool => some .flag
  | _ => none

def slot (f : Schema.Func) (i : Nat) := f.locals[i]?.bind (fun d => scalar d.ty)

def Scalar.bit : Scalar → Bool
  | .flag => true
  | .num _ => false

def width : Schema.IntTy → Nat
  | .I8 | .U8 => 8
  | .I16 | .U16 => 16
  | .I32 | .U32 => 32
  | .I64 | .U64 | .Usize => 64
  | .I128 | .U128 => 128

def signed : Schema.IntTy → Bool
  | .I8 | .I16 | .I32 | .I64 | .I128 => true
  | _ => false

def lo (k : Schema.IntTy) : Int := if signed k then -(2^(width k - 1)) else 0
def hi (k : Schema.IntTy) : Int := 2^(width k - (signed k).toNat) - 1

def Scalar.fits : Scalar → Int → Prop
  | .flag,x => x = 0 ∨ x = 1
  | .num k,x => lo k ≤ x ∧ x ≤ hi k

instance (k : Scalar) (x : Int) : Decidable (k.fits x) := by
  cases k <;> unfold Scalar.fits <;> infer_instance

/-- Shared typed syntax. Comparisons in runtime expressions return a Boolean
data value. Mathematical comparisons in contracts denote propositions. -/
inductive Expr where
  | localVar (i : Nat)
  | result
  | lit (x : Int)
  | flag (b : Bool)
  | bin (op : Bin) (a b : Expr)
  | conj (a b : Expr)
  | decide (p : Expr)
  | neg (a : Expr)

/-- Evaluation fails on an absent local or result. There is no default
zero for an uninitialized source. -/
def eval (s : State) (r : Option Int) : Expr → Option Int
  | .localVar i => s i
  | .result => r
  | .lit x => some x
  | .flag b => some (if b then 1 else 0)
  | .bin op a b => return compute op (← eval s r a) (← eval s r b)
  | .conj a b => do
    let x ← eval s r a
    let y ← eval s r b
    return if x = 1 ∧ y = 1 then 1 else 0
  | .decide a => do
    let x ← eval s r a
    return if x = 1 then 1 else 0
  | .neg a => return -(← eval s r a)

def Frame (f : Schema.Func) (s : State) : Prop :=
  ∀ i x, s i = some x → ∃ k, slot f i = some k ∧ k.fits x

/-- Canonical decimal syntax, reduced by the kernel over characters.
Reject an empty magnitude, leading zeros and negative zero. -/
def literal (text : String) : Option Int := do
  let (negative,ds) := match text.toList with
    | '-' :: tail => (true,tail)
    | digits => (false,digits)
  guard (!ds.isEmpty && ds.all Char.isDigit && (ds.head? != some '0' || ds.length == 1))
  let magnitude : Nat := ds.foldl (fun n c => 10*n + (c.toNat - 48)) 0
  guard (!negative || magnitude != 0)
  return if negative then -(magnitude : Int) else magnitude

theorem literals :
    literal "-2147483648" = some (-2147483648) ∧ literal "0" = some 0 ∧
    literal "18446744073709551616" = some 18446744073709551616 ∧
    literal "-0" = none ∧ literal "01" = none ∧ literal "-" = none ∧
    literal "+3" = none ∧ literal "" = none := by decide +kernel

def operand (f : Schema.Func) : Schema.Operand → Option (Scalar × Expr)
  | .Copy i => return (← slot f i, .localVar i)
  | .Const (.Int text k) => do
    let x ← literal text
    guard ((Scalar.num k).fits x)
    return (.num k,.lit x)
  | .Const (.Bool b) => some (.flag,.flag b)
  | _ => none

def expect (f : Schema.Func) (x : Schema.Operand) (k : Scalar) : Option Expr := do
  let (src,e) ← operand f x
  guard (src == k)
  return e

def bin : Schema.BinOp → Option Bin
  | .Add => some .add | .Sub => some .sub | .Mul => some .mul
  | .Eq => some .eq | .Ne => some .ne | .Lt => some .lt
  | .Le => some .le | .Gt => some .gt | .Ge => some .ge
  | _ => none

def specBin : Schema.SpecBinOp → Option Bin
  | .Add => some .add | .Sub => some .sub | .Mul => some .mul
  | .Eq => some .eq | .Ne => some .ne | .Lt => some .lt
  | .Le => some .le | .Gt => some .gt | .Ge => some .ge
  | _ => none

inductive SortOf where
  | word (k : Schema.IntTy)
  | math
  | prop
  deriving DecidableEq

/-- The parameter-only flag prevents contracts from referring to
temporaries. A result is legal only in a postcondition. -/
def formula (f : Schema.Func) (params post : Bool) :
    Nat → Schema.Spec → Option (SortOf × Expr)
  | 0, _ => none
  | _+1, ⟨.Local i,.Int k,_⟩ => do
    guard ((!params || i < f.params.length) && slot f i == some (.num k))
    return (.word k,.localVar i)
  | _+1, ⟨.Result,.Int k,_⟩ => do
    guard (post && scalar f.ret == some (.num k))
    return (.word k,.result)
  | _+1, ⟨.Int text,.Int k,_⟩ => do
    let x ← literal text
    guard ((Scalar.num k).fits x)
    return (.word k,.lit x)
  | _+1, ⟨.Int text,.MathInt,_⟩ => return (.math,.lit (← literal text))
  | d+1, ⟨.Lift arg,.MathInt,_⟩ => do
    let (.word _,e) ← formula f params post d arg | none
    return (.math,e)
  | d+1, ⟨.Neg arg,.MathInt,_⟩ => do
    let (.math,e) ← formula f params post d arg | none
    return (.math,.neg e)
  | d+1, ⟨.Binary op a b,ty,_⟩ => do
    let (ka,x) ← formula f params post d a
    let (kb,y) ← formula f params post d b
    guard (ka == kb)
    if op == .And then
      guard (ka == .prop && (match ty with | .Bool => true | _ => false))
      return (.prop,.conj x y)
    let o ← specBin op
    if outputKind o then
      guard ((match ty with | .Bool => true | _ => false) &&
        (ka == .math || (ka != .prop && (o == .eq || o == .ne))))
      return (.prop,.bin o x y)
    guard (ka == .math && (match ty with | .MathInt => true | _ => false))
    return (.math,.bin o x y)
  | _+1,_ => none

def prop (f : Schema.Func) (params post : Bool) (a : Schema.Spec) : Option Expr := do
  let (.prop,e) ← formula f params post 128 a | none
  return e

def clauses (f : Schema.Func) (post : Bool) (xs : List Schema.Clause) : Option (List Expr) :=
  xs.mapM fun a => do
    guard (a.origin == .Inline || a.origin == .SpecFile)
    prop f true post a.prop

/-- A runtime arithmetic operation or narrowing conversion checks the
destination bounds. A copy or comparison requires no arithmetic goal. -/
def rhs (f : Schema.Func) (k : Scalar) : Schema.Rvalue → Option (Expr × Bool)
  | .Use a => return (← expect f a k,false)
  | .Cast a ty false => do
    let (.num _,x) ← operand f a | none
    guard (k == .num ty)
    return (x,true)
  | .Unary .Neg a => do
    let .num ty := k | none
    guard (signed ty)
    return (.neg (← expect f a k),true)
  | .Binary op a b => do
    let o ← bin op
    let (.num ty,x) ← operand f a | none
    let y ← expect f b (.num ty)
    if outputKind o then
      guard (k == .flag)
      return (.decide (.bin o x y),false)
    guard (k == .num ty)
    return (.bin o x y,true)
  | _ => none

/-- The only legal unchecked assignments are statically in range. -/
def plain (f : Schema.Func) (k : Scalar) : Expr → Bool
  | .localVar i => slot f i == some k
  | .lit n => decide (k.fits n)
  | .flag _ | .decide _ => k == .flag
  | _ => false

inductive Action where
  | write (dst : Nat) (kind : Scalar) (value : Expr) (checked fresh : Bool)
  | check (a : Expr)
  | branch (test : Expr) (yes no : List Schema.Stmt)

def action (f : Schema.Func) : Schema.StmtKind → Option Action
  | .Let dst rv => do
    guard (f.params.length ≤ dst)
    let k ← slot f dst
    let (e,c) ← rhs f k rv
    return .write dst k e c true
  | .Assign ⟨dst,[]⟩ a => do
    let d ← f.locals[dst]?
    guard (d.isMutable && f.params.length ≤ dst)
    let k ← slot f dst
    return .write dst k (← expect f a k) false false
  | .Ghost (.Assert p hint) => do
    match hint with
    | .Unfold _ => none
    | _ => return .check (← prop f false false p)
  | .If x a b => return .branch (← expect f x .flag) a b
  | _ => none

def perform (nested : List Schema.Stmt → State → Option State) (step : Action)
    (s : State) : Option State := do
  match step with
  | .write i k e _ _ => do
    let x ← eval s none e
    guard (k.fits x)
    return Bridge.set s i x
  | .check p => do
    guard (eval s none p = some 1)
    return s
  | .branch test yes no => do
    let flag ← eval s none test
    guard (flag = 0 ∨ flag = 1)
    nested (if flag = 1 then yes else no) s

/-- The executable block takes a bound on structural depth. Accepted code
will execute to the same result at every greater bound. -/
def execute (f : Schema.Func) : Nat → List Schema.Stmt → State → Option State
  | 0,_,_ => none
  | _+1,[],s => some s
  | n+1,a :: rest,s => do
    let op ← action f a.kind
    let t ← perform (execute f n) op s
    execute f n rest t

def TrueAt (s : State) (r : Option Int) (qs : List Expr) : Prop :=
  ∀ q ∈ qs, eval s r q = some 1

structure Body where
  pre : List Expr
  stmts : List Schema.Stmt
  last : Nat
  result : Expr
  ret : Scalar
  post : List Expr

def body (f : Schema.Func) : Option Body := do
  let raw ← f.body
  let ⟨.Return (some x),site,_⟩ :: rev := raw.reverse | none
  let .num k ← scalar f.ret | none
  let ans ← expect f x (.num k)
  return ⟨← clauses f false f.requires,rev.reverse,site,ans,.num k,← clauses f true f.ensures⟩

def Admitted (f : Schema.Func) (b : Body) (args : List Int) :=
  args.length = f.params.length ∧ Frame f (initial args) ∧ TrueAt (initial args) none b.pre

def Returns (f : Schema.Func) (b : Body) (args : List Int) (n : Nat) (s : State) (v : Int) :=
  execute f n b.stmts (initial args) = some s ∧ eval s none b.result = some v ∧
  b.ret.fits v ∧ TrueAt s (some v) b.post ∧ Frame f s ∧
  ∀ i, i < f.params.length → s i = (initial args) i

def Correct (f : Schema.Func) (n : Nat) : Prop :=
  ∃ b, body f = some b ∧ ∀ args, Admitted f b args →
    ∃ s v, ∀ m, n ≤ m → Returns f b args m s v

end Makoto.S1.CoreVC
