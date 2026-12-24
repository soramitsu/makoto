import Std

/-! A restricted machine for the two ConditionHolds definitions.
Missing locals, non-Boolean conditions, fallthrough and exhausted fuel fail.
Code addresses are zero-based, relative to the start of each program. -/
namespace NiuePay.Condition
set_option autoImplicit false

inductive Expr where
  | num (value : Nat)
  | cond
  | flag (position : Nat)
  | localAt (index : Nat)
  | eq (x y : Expr)
  | ne (x y : Expr)
  | neg (x : Expr)
  | both (x y : Expr)
  | mask (x y : Expr)
  | sub (x y : Expr)
  | shr (x y : Expr)
  | select (x : Expr) (hi lo : Nat)
  | update (x i bit : Expr)

inductive Step where
  | put (dst : Nat) (expr : Expr)
  | test (expr : Expr) (otherwise : Nat)
  | jump (pc : Nat)
  | stop (expr : Expr)
  | reject

abbrev Store := List (Nat × Nat)
def boolean : Nat → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

def eval (f d : Nat) (s : Store) : Expr → Option Nat
  | .num n => some n
  | .cond => some d
  | .flag i => some (f.testBit i).toNat
  | .localAt i => s.lookup i
  | .eq x y => do return ((← eval f d s x) == (← eval f d s y)).toNat
  | .ne x y => do return ((← eval f d s x) != (← eval f d s y)).toNat
  | .neg x => do return (!(← boolean (← eval f d s x))).toNat
  | .both x y => do
      if ← boolean (← eval f d s x) then return (← boolean (← eval f d s y)).toNat
      else return 0
  | .mask x y => do return (← eval f d s x) &&& (← eval f d s y)
  | .sub x y => do
      let a ← eval f d s x
      let b ← eval f d s y
      guard (b ≤ a)
      return a-b
  | .shr x y => do
      let n ← eval f d s y
      guard (n < 64)
      return (← eval f d s x) >>> n
  | .select x hi lo => do
      guard (lo ≤ hi ∧ hi < 4)
      return ((← eval f d s x) >>> lo) % 2^(hi+1-lo)
  | .update x i bit => do
      let a ← eval f d s x
      let k ← eval f d s i
      let b ← boolean (← eval f d s bit)
      guard (k < 64)
      return a - (a.testBit k).toNat * 2^k + b.toNat * 2^k

def run (f d : Nat) (code : List Step) : Nat → Nat → Store → Option Bool
  | 0, _, _ => none
  | fuel+1, pc, s => do
      match ← code[pc]? with
      | .put i x => run f d code fuel (pc+1) ((i,← eval f d s x)::s)
      | .test p alt =>
        let b ← boolean (← eval f d s p)
        run f d code fuel (if b then pc+1 else alt) s
      | .jump i => run f d code fuel i s
      | .stop x => boolean (← eval f d s x)
      | .reject => none

def execute (code : List Step) (f d : Nat) : Option Bool :=
  run f d code code.length 0 []

def model (f d : Nat) : Bool :=
  let n := f.testBit 3
  let z := f.testBit 2
  let c := f.testBit 1
  let v := f.testBit 0
  let b := match d/2 with
    | 0 => z
    | 1 => c
    | 2 => n
    | 3 => v
    | 4 => c && !z
    | 5 => n == v
    | 6 => n == v && !z
    | _ => true
  if d%2 == 1 && d != 15 then !b else b

theorem controls :
    execute [.stop (.localAt 0)] 0 0 = none ∧
    execute [.jump 0] 0 0 = none ∧
    execute [.test (.num 2) 1, .stop (.num 1)] 0 0 = none ∧
    model 0 15 = true ∧ model 0 14 = true := by decide +kernel

#print axioms controls
end NiuePay.Condition
