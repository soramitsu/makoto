/- Normal, input-free execution of the integer and array fragment used by
   the seven Windows stdout programs. The frontend checks the contracts,
   types and disjoint loans before the projection into this language. -/
import WriteSuccess

namespace Windows.Writer

inductive Ty where
  | u (bits : Nat)
  | i (bits : Nat)

inductive Atom where
  | num (v : Int)
  | copy (id : Nat)
  | flag (b : Bool)
  | absent
  | unit

inductive Op where
  | add | sub | div | rem | eq | lt | gt | band | bor | bxor | shl | shr

inductive Rhs where
  | use (arg : Atom)
  | load (id : Nat) (index : Option Nat)
  | binary (op : Op) (ty : Ty) (a b : Atom)
  | cast (to : Ty) (a : Atom)
  | someVal (a : Atom)
  | array (items : List Atom)
  | repeatVal (len : Nat) (elem : Atom)
  | len (id : Nat)

inductive Arg where
  | value (v : Atom)
  | mut (id : Nat)
  | shared (id : Nat)

inductive Format where
  | unsigned | signed | boolean

inductive Stmt where
  | bind (dst : Nat) (value : Rhs)
  | check (dst buf : Nat) (index : Atom)
  | assign (dst : Nat) (index : Option Nat) (value : Atom)
  | call (dst : Option Nat) (callee : Nat) (args : List Arg)
  | print (fmt : Format) (arg : Atom)
  | bytes (data : List Nat)
  | branch (cond : Atom) (yes no : List Stmt)
  | switch (arg : Atom) (binder : Nat) (present absent : List Stmt)
  | loop (head : List Stmt) (cond : Atom) (body : List Stmt)
  | ret (arg : Atom)

structure Fn where
  localCount : Nat
  body : List Stmt

structure Program where
  functions : List (Option Fn)
  entry : Nat

inductive Value where
  | num (v : Int)
  | flag (b : Bool)
  | vector (xs : List Int)
  | optional (v : Option Int)
  | unit

abbrev Frame := List (Option Value)

private def get (f : Frame) (i : Nat) : Option Value := f[i]?.join

private def set (f : Frame) (i : Nat) (v : Value) : Option Frame := do
  guard (i < f.length)
  return f.set i (some v)

private def operand (f : Frame) : Atom → Option Value
  | .num n => some (.num n)
  | .flag b => some (.flag b)
  | .copy i => get f i
  | .absent => some (.optional none)
  | .unit => some .unit

private def number (f : Frame) (a : Atom) : Option Int := do
  let .num n ← operand f a | none
  return n

private def array (f : Frame) (buf : Nat) : Option (List Int) := do
  let .vector xs ← get f buf | none
  return xs

private def index (f : Frame) (buf : Nat) (a : Atom) : Option (List Int × Nat) := do
  let xs ← array f buf
  let i ← number f a
  guard (0 ≤ i ∧ i.toNat < xs.length)
  return (xs, i.toNat)

private def Ty.bits : Ty → Nat
  | .u n | .i n => n

private def Ty.min : Ty → Int
  | .u _ => 0
  | .i n => -(2 ^ (n - 1))

private def checked (t : Ty) (v : Int) : Option Value := do
  guard (t.min ≤ v ∧ v < t.min + 2 ^ t.bits)
  return .num v

-- Division rounds toward zero, including for negative divisors. Both
-- quotient and remainder reject signed MIN / -1 before computing a value.
private def binary (op : Op) (t : Ty) (x y : Int) : Option Value := do
  match op with
  | .eq => return .flag (x == y)
  | .gt => return .flag (decide (x > y))
  | .lt => return .flag (decide (x < y))
  | .add => checked t (x + y)
  | .sub => checked t (x - y)
  | .div | .rem =>
    guard (y ≠ 0 ∧ ¬ (x = t.min ∧ y = -1))
    match op with
    | .div => checked t (x.tdiv y)
    | _ => checked t (x.tmod y)
  | .shl | .shr =>
    guard (0 ≤ y ∧ y.toNat < t.bits)
    match op with
    | .shl => checked t (x * 2 ^ y.toNat)
    | _ => checked t (x / 2 ^ y.toNat)
  | .band | .bor | .bxor =>
    let .u _ := t | none
    let r := match op with
      | .band => x.toNat &&& y.toNat
      | .bor => x.toNat ||| y.toNat
      | _ => x.toNat ^^^ y.toNat
    checked t r

private def rhs (f : Frame) : Rhs → Option Value
  | .use a => operand f a
  | .load id none => get f id
  | .load id (some i) => do
    let (xs, j) ← index f id (.copy i)
    return .num (← xs[j]?)
  | .binary op t a b => do binary op t (← number f a) (← number f b)
  | .cast t a => do checked t (← number f a)
  | .someVal a => do return .optional (some (← number f a))
  | .array items => do return .vector (← items.mapM (number f))
  | .repeatVal len a => do return .vector (List.replicate len (← number f a))
  | .len id => do return .num (← array f id).length

private def assign (f : Frame) (dst : Nat) (a : Atom) : Option Nat → Option Frame
  | none => do set f dst (← operand f a)
  | some i => do
    let (xs, j) ← index f dst (.copy i)
    set f dst (.vector (xs.set j (← number f a)))

private def argument (f : Frame) : Arg → Option Value
  | .value a => operand f a
  | .mut i | .shared i => get f i

-- References in this fragment are whole locals with disjoint mutable
-- arguments. Only mutable parameters are copied back to the caller.
private def restore (after : Frame) (f : Frame) (i : Nat) : List Arg → Option Frame
  | [] => some f
  | .mut dst :: rest => do restore after (← set f dst (← get after i)) (i+1) rest
  | _ :: rest => restore after f (i+1) rest

private def digits : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | k+1, n => do
    if n < 10 then return [48 + n]
    return (← digits k (n / 10)) ++ [48 + n % 10]

private def display (fmt : Format) (v : Value) : Option (List Nat) := do
  match fmt, v with
  | .unsigned, .num n =>
    guard (0 ≤ n)
    digits 20 n.toNat
  | .signed, .num n =>
    return (if n < 0 then [45] else []) ++ (← digits 20 n.natAbs)
  | .boolean, .flag b => return if b then [116,114,117,101] else [102,97,108,115,101]
  | _, _ => none

-- Re-evaluate the loop head on every iteration. A return inside an
-- arm or loop exits the current function, dropping its continuation.
def execute (p : Program) : Nat → List Stmt → Frame → List Nat →
    Option (Value × Frame × List Nat)
  | 0, _, _, _ => none
  | _+1, [], _, _ => none
  | fuel+1, stmt :: rest, f, out => do
    match stmt with
    | .ret a => return (← operand f a, f, out)
    | .bind dst r => execute p fuel rest (← set f dst (← rhs f r)) out
    | .check dst buf a =>
      let (_, i) ← index f buf a
      execute p fuel rest (← set f dst (.num i)) out
    | .assign dst i a => execute p fuel rest (← assign f dst a i) out
    | .print fmt a => execute p fuel rest f (out ++ (← display fmt (← operand f a)))
    | .bytes data => execute p fuel rest f (out ++ data)
    | .branch cond yes no =>
      let .flag b ← operand f cond | none
      execute p fuel ((if b then yes else no) ++ rest) f out
    | .switch a binder present absent =>
      let .optional v ← operand f a | none
      match v with
      | some n => execute p fuel (present ++ rest) (← set f binder (.num n)) out
      | none => execute p fuel (absent ++ rest) f out
    | .loop head cond body =>
      execute p fuel (head ++ (.branch cond (body ++ [stmt]) [] :: rest)) f out
    | .call dst callee args =>
      let fn ← p.functions[callee]?.join
      let params ← args.mapM (argument f)
      guard (params.length ≤ fn.localCount)
      let frame := params.map some ++ List.replicate (fn.localCount - params.length) none
      let (v, after, output) ← execute p fuel fn.body frame out
      let caller ← restore after f 0 args
      let caller ← match dst with
        | none => some caller
        | some i => set caller i v
      execute p fuel rest caller output

def evaluate (p : Program) (fuel := 512) : Option (List Nat × Nat) := do
  let fn ← p.functions[p.entry]?.join
  let (value, _, out) ← execute p fuel fn.body (List.replicate fn.localCount none) []
  match value with
  | .unit => return (out, 0)
  | .num n =>
    guard (0 ≤ n ∧ n < 256)
    return (out, n.toNat)
  | _ => none

def Agrees (p : Program) (file : Option Image) (rows : List (List Nat)) : Prop :=
  ∃ status, evaluate p = some (rows.flatten, status) ∧
    (∀ cfg, Checks file cfg ⟨writeOutput cfg [] 0 rows, status, [], []⟩) ∧
    (∀ cfg, SuccessfulWrites cfg → Checks file cfg ⟨rows.flatten, status, [], []⟩)

end Windows.Writer
