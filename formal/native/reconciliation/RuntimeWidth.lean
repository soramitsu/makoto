import TopDepth

/-! Arithmetic inside the emitted width helpers. Signed integer operations use
the mathematical runtime contracts. Assertion failure is separate from a
successful return. Inputs to the two exception tails are their local flags. -/

namespace NiuePay.TopControl.Live
set_option autoImplicit false

inductive Expr where
  | lit (n : Nat)
  | x | y | width | valid | from32 | currentEL | targetEL
  | plus (a b : Expr)
  | minus (a b : Expr)
  | trunc (a b : Expr)
  | lt (a b : Expr)
  | gt (a b : Expr)
  | lteq (a b : Expr)
  | eq (a b : Expr)
  | choose (c a b : Expr)

structure Inputs where
  x : Int := 0
  y : Int := 0
  width : Int := 0
  valid : Bool := false
  from32 : Bool := false
  currentEL : Nat := 0
  targetEL : Nat := 0

def arithmetic (i : Inputs) : Expr → Int
  | .lit n => n
  | .x => i.x
  | .y => i.y
  | .width => i.width
  | .valid => if i.valid then 1 else 0
  | .from32 => if i.from32 then 1 else 0
  | .currentEL => i.currentEL
  | .targetEL => i.targetEL
  | .plus a b => arithmetic i a + arithmetic i b
  | .minus a b => arithmetic i a - arithmetic i b
  | .trunc a b => Int.tdiv (arithmetic i a) (arithmetic i b)
  | .lt a b => if arithmetic i a < arithmetic i b then 1 else 0
  | .gt a b => if arithmetic i a > arithmetic i b then 1 else 0
  | .lteq a b => if arithmetic i a ≤ arithmetic i b then 1 else 0
  | .eq a b => if arithmetic i a = arithmetic i b then 1 else 0
  | .choose c a b => if arithmetic i c = 0 then arithmetic i b else arithmetic i a

structure Code where
  tag : Nat
  yes : Nat
  no : Nat
  division : Expr
  nextDivisor : Nat
  bounds : Expr
  high : Expr
  low : Expr
  il32 : Expr
  il64 : Expr
  legal : Expr

def length (p : Code) (enc : Nat) : Int := if enc = p.tag then p.yes else p.no

def divide (p : Code) (x y : Int) : Int := arithmetic {x, y} p.division

def step (p : Code) (enc divisor : Nat) : Int := divide p (length p enc) divisor

def offset (n : Nat) (k : Tree) : Tree :=
  if n = 4 then .advance true k else .write .pc (.add64 (.reg .pc) (.lit n)) k

def advance (p : Code) (divisor : Nat) (k : Tree) : Tree :=
  .test (.eq (.reg .enc) (.lit p.tag))
    (offset (divide p p.yes divisor).toNat k) (offset (divide p p.no divisor).toNat k)

theorem offset_eval {α : Type} (invoke : Invoke α) (n : Nat) (k : Tree) (f : Frame α) :
    eval invoke (offset n k) f =
      eval invoke k {f with world := f.world.write .pc ((f.world.reg .pc + n) % 2^64)} := by
  by_cases h : n = 4 <;> simp [offset,h,eval,increment,val]

theorem advance_eval {α : Type} (invoke : Invoke α) (p : Code) (divisor : Nat)
    (k : Tree) (f : Frame α) :
    eval invoke (advance p divisor k) f = eval invoke k
      {f with world := f.world.write .pc (
          (f.world.reg .pc + (step p (f.world.reg .enc) divisor).toNat) % 2^64)} := by
  by_cases h : f.world.reg .enc = p.tag <;>
    simp [advance,eval,val,step,length,h,offset_eval]

/-- The C helper checks its bounds before converting the high index to
a machine integer. The proof of safe conversion is separate. -/
def address (p : Code) (pc enc : Nat) (n : Int) : Option Nat :=
  let i : Inputs := { x := n }
  if arithmetic i p.bounds = 0 then none
  else
    let hi := arithmetic i p.high
    let lo := arithmetic i p.low
    let sum := (pc + (step p enc p.nextDivisor).toNat) % 2^64
    some ((sum / 2^lo.toNat) % 2^(hi - lo + 1).toNat)

def exception32 (p : Code) (enc : Nat) (valid : Bool) : Int :=
  arithmetic { valid, width := length p enc } p.il32

def exception64 (p : Code) (enc : Nat) (valid from32 : Bool) : Option Int :=
  let i : Inputs := { valid, from32, width := length p enc }
  if arithmetic i p.legal = 0 then none else some (arithmetic i p.il64)

/- Formulae for the corresponding spans of fetch.sail, arith.sail and
v8_base.sail. The source reader checks the statements and bindings. -/
def sailDivide (x y : Int) : Int :=
  if x < 0 ∧ y > 0 then Int.tdiv (x + 1) y - 1
  else if x > 0 ∧ y < 0 then Int.tdiv (x - 1) y - 1
  else Int.tdiv x y

def sailLength (enc : Nat) : Int := if enc = 2 then 16 else 32

def sailOffset (enc : Nat) : Int := sailDivide (sailLength enc) 8

def sailAddress (pc enc : Nat) (n : Int) : Option Nat :=
  if 0 ≤ n - 1 ∧ n - 1 < 64 then
    some (((pc + (sailOffset enc).toNat) % 2^64) % 2^n.toNat)
  else none

def sailIL (enc : Nat) (valid : Bool) : Int :=
  if valid then if sailLength enc = 32 then 1 else 0 else 1

def sailIL64 (enc : Nat) (valid from32 : Bool) : Option Int :=
  if from32 = true ∨ sailIL enc valid = 1 then some (sailIL enc valid) else none

end NiuePay.TopControl.Live
