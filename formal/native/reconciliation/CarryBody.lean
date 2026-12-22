import SailAddition

/-! Denotation of the fragment used by the two AddWithCarry bodies.
Expressions denote values, not references. The C reader performs
symbolic substitution in program order and takes deep copies at COPY.
Sail integers and the C runtime's sail_int have mathematical Int
semantics. Machine conversion, insertion and shifting are separate
operations. A failed type/range check produces no result. -/
namespace NiuePay.CarryBody
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

inductive Expr where
  | x | y | width | carry | fixedCarry
  | lit (v : Int) | machine (v : Int) | fixed (v : Nat) | bit (v : Nat)
  | uint (a : Expr) | sint (a : Expr) | len (a : Expr) | zeros (n : Expr)
  | narrow (i : Expr) | widen (i : Expr) | convert (f : Expr) (n : Nat)
  | add (a b : Expr) | sub (a b : Expr) | eq (a b : Expr)
  | getSlice (len i offset : Expr) | access (a index : Expr)
  | choose (p t f : Expr)
  | append (a b : Expr) | shlOr (a b : Expr) (n : Nat)
  | update0 (initial value : Expr)
  deriving DecidableEq, Repr

inductive Value where
  | bits (width data : Nat)
  | integer (i : Int)
  | machine (i : Int)
  | fixed (f : Nat)
  | flag (b : Bool)
  | invalid
  deriving DecidableEq, Repr

structure Args where
  width : Nat
  x : Nat
  y : Nat
  carry : Nat

def Value.toUnsigned : Value → Value
  | .bits _ v => .integer v
  | _ => .invalid

def Value.toSigned : Value → Value
  | .bits w v => .integer (BitVec.ofNat w v).toInt
  | _ => .invalid

def Value.length : Value → Value
  | .bits w _ => .integer w
  | _ => .invalid

def Value.zeros : Value → Value
  | .integer n => if n ≥ 0 then .bits n.toNat 0 else .invalid
  | _ => .invalid

/-- The only sail_int to mach_int conversions are unsigned. -/
def Value.narrow : Value → Value
  | .integer n => if 0 ≤ n ∧ n.toNat < 2^63 then .machine n else .invalid
  | _ => .invalid

def Value.widen : Value → Value
  | .machine i => .integer i
  | _ => .invalid

def Value.convert (n : Nat) : Value → Value
  | .fixed x => .bits n (x % 2^n)
  | _ => .invalid

def Value.arith (op : Int → Int → Int) : Value → Value → Value
  | .integer x, .integer y => .integer (op x y)
  | _, _ => .invalid

def Value.equal : Value → Value → Value
  | .integer x, .integer y => .flag (decide (x = y))
  | .bits n x, .bits m y => .flag (decide (n = m ∧ x = y))
  | _, _ => .invalid

/-- Only nonnegative integer inputs reach get_slice_int here. -/
def Value.getSlice : Value → Value → Value → Value
  | .integer len, .integer i, .integer offset =>
    if 0 ≤ len ∧ 0 ≤ i ∧ 0 ≤ offset then
      .bits len.toNat ((i.toNat >>> offset.toNat) % 2^len.toNat)
    else .invalid
  | _, _, _ => .invalid

def Value.access : Value → Value → Value
  | .bits n x, .integer i =>
    if 0 ≤ i ∧ i.toNat < n then .bits 1 (x.testBit i.toNat).toNat else .invalid
  | _, _ => .invalid

def Value.choose : Value → Value → Value → Value
  | .flag b, t, f => if b then t else f
  | _, _, _ => .invalid

def Value.append : Value → Value → Value
  | .bits n x, .bits m y => .bits (n+m) ((x <<< m) ||| y)
  | _, _ => .invalid

def Value.shlOr (n : Nat) : Value → Value → Value
  | .fixed x, .fixed y =>
    if n < 64 then .fixed (((x <<< n) ||| y) % 2^64) else .invalid
  | _, _ => .invalid

def Value.update0 : Value → Value → Value
  | .fixed x, .bits 1 b => .fixed ((x &&& (2^64-2)) ||| b)
  | _, _ => .invalid

def eval (σ : Args) : Expr → Value
  | .x => .bits σ.width σ.x
  | .y => .bits σ.width σ.y
  | .width => .integer σ.width
  | .carry => .bits 1 σ.carry
  | .fixedCarry => .fixed σ.carry
  | .lit i => .integer i
  | .machine i => .machine i
  | .fixed f => .fixed f
  | .bit b => .bits 1 b
  | .uint a => (eval σ a).toUnsigned
  | .sint a => (eval σ a).toSigned
  | .len a => (eval σ a).length
  | .zeros n => (eval σ n).zeros
  | .narrow i => (eval σ i).narrow
  | .widen i => (eval σ i).widen
  | .convert f n => (eval σ f).convert n
  | .add a b => Value.arith (· + ·) (eval σ a) (eval σ b)
  | .sub a b => Value.arith (· - ·) (eval σ a) (eval σ b)
  | .eq a b => (eval σ a).equal (eval σ b)
  | .getSlice len i offset => (eval σ len).getSlice (eval σ i) (eval σ offset)
  | .access a i => (eval σ a).access (eval σ i)
  | .choose p t f => (eval σ p).choose (eval σ t) (eval σ f)
  | .append a b => (eval σ a).append (eval σ b)
  | .shlOr a b n => Value.shlOr n (eval σ a) (eval σ b)
  | .update0 initial value => (eval σ initial).update0 (eval σ value)

abbrev Result := Expr × Expr

/-- The C tuple stores NZCV in a 64-bit cell. Verify the unused
60 bits are zero at the observation boundary. -/
def output (c : Bool) (σ : Args) (r : Result) : Option (Nat × Nat) :=
  match eval σ r.1, eval σ r.2 with
  | .bits w v, .bits 4 flags => if !c && w == σ.width then some (v,flags) else none
  | .bits w v, .fixed flags =>
      if c && w == σ.width && flags < 16 then some (v,flags) else none
  | _, _ => none

/- Normal forms to be checked against the independent source and C
readers. No instruction decoder or mathematical adder occurs here. -/
def carryArg (c : Bool) : Expr :=
  if c then .widen (.narrow (.uint (.convert .fixedCarry 1))) else .uint .carry

def constant (c : Bool) (i : Int) : Expr :=
  if c then .widen (.machine i) else .lit i

def high (c : Bool) : Expr :=
  .sub (if c then .len .y else .width) (constant c 1)

def unsignedSum (c : Bool) : Expr := .add (.add (.uint .x) (.uint .y)) (carryArg c)
def signedSum (c : Bool) : Expr := .add (.add (.sint .x) (.sint .y)) (carryArg c)

def result (c : Bool) : Expr :=
  .getSlice (.add (.sub (high c) (constant c 0)) (constant c 1))
    (unsignedSum c) (constant c 0)

def pack (c : Bool) (p q : Expr) : Expr :=
  if c then .shlOr p q 1 else .append p q

def form (c : Bool) : Result :=
  let r := result c
  let bit := if c then Expr.fixed else Expr.bit
  let msb := Expr.access r (high c)
  let n := if c then Expr.update0 (.fixed 0) msb else msb
  let z := Expr.choose (.eq r (.zeros (.len r))) (bit 1) (bit 0)
  let carryBit := Expr.choose (.eq (.uint r) (unsignedSum c)) (bit 0) (bit 1)
  let v := Expr.choose (.eq (.sint r) (signedSum c)) (bit 0) (bit 1)
  (r,pack c (pack c (pack c n z) carryBit) v)

end NiuePay.CarryBody
