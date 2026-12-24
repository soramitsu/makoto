import RetailDecode

/-! Small language for the register access helpers. All values of the register
file are arbitrary naturals. The physical projections read 64 bits for R and
2048 bits for Z. Vector writes retain all 2048 bits until projection. -/
namespace NiuePay.RegisterBody
open RetailDecode
set_option autoImplicit false

abbrev Cases := List (Option Nat × Nat)

def select (n : Nat) : Cases → Option Nat
  | [] => none
  | (none,k)::_ => some k
  | (some i,k)::rest => if n = i then some k else select n rest

structure Args where
  n : Nat
  width : Nat
  part : Nat := 0
  value : Nat := 0
  sve : Bool := false
  vl : Nat := 128
  clear : Bool := false

inductive Index where
  | n | width | part | vl
  | lit (v : Nat)
  | sub (x y : Index)
  | mul (x y : Index)
  | sve (yes no : Index)
  deriving DecidableEq, Repr

def Index.eval (a : Args) : Index → Nat
  | .n => a.n
  | .width => a.width
  | .part => a.part
  | .vl => a.vl
  | .lit v => v
  | .sub x y => x.eval a - y.eval a
  | .mul x y => x.eval a * y.eval a
  | .sve x y => if a.sve then x.eval a else y.eval a

inductive Test where
  | eq (x y : Index)
  | ne (x y : Index)
  | le (x y : Index)
  | lt (x y : Index)
  | both (x y : Test)
  | either (x y : Test)
  | clear
  deriving DecidableEq, Repr

def Test.eval (a : Args) : Test → Bool
  | .eq x y => x.eval a == y.eval a
  | .ne x y => x.eval a != y.eval a
  | .le x y => decide (x.eval a ≤ y.eval a)
  | .lt x y => decide (x.eval a < y.eval a)
  | .both x y => x.eval a && y.eval a
  | .either x y => x.eval a || y.eval a
  | .clear => a.clear

inductive Bits where
  | value
  | zeros (w : Index)
  | getR (i : Index)
  | getZ (i : Index)
  | getV (i w : Index)
  | slice (x : Bits) (hi lo : Index)
  | extend (x : Bits) (w : Index)
  | updateLow (x : Bits) (hi lo : Index) (v : Bits)
  | unpack64 (x : Bits)
  | small (x : Bits)
  | fixed (x : Bits)
  deriving DecidableEq, Repr

inductive Body where
  | check (g : Test) (next : Body)
  | branch (g : Test) (yes no : Body)
  | result (b : Bits)
  | setR (i : Index) (b : Bits)
  | setZ (i : Index) (b : Bits)
  | skip
  deriving DecidableEq, Repr

structure Model where
  read : Cases
  write : Cases
  xRead : Body
  xSet : Body
  vRead : Body
  vPart : Body
  vSet : Body

structure Word where
  width : Nat
  bits : Nat
  deriving DecidableEq, Repr

/-- Input words are taken modulo their declared width. In-range, zero
extension preserves the unsigned value, independently of the new width. -/
def word (w v : Nat) : Word := ⟨w,v % 2^w⟩

def slice (x : Word) (hi lo : Nat) : Option Word :=
  if lo ≤ hi ∧ hi < x.width then some (word (hi-lo+1) (x.bits / 2^lo)) else none

def extend (x : Word) (w : Nat) : Option Word :=
  if x.width ≤ w then some ⟨w,x.bits⟩ else none

def updateLow (x : Word) (hi lo : Nat) (v : Word) : Option Word :=
  if lo = 0 ∧ hi < x.width ∧ hi+1 = v.width then
    some ⟨x.width,x.bits / 2^v.width * 2^v.width + v.bits⟩
  else none

abbrev Subcall := Nat → Nat → Option Word

def Bits.eval (r : Registers) (a : Args) (casesR : Cases) (vRead : Subcall) :
    Bits → Option Word
  | .value => some (word a.width a.value)
  | .zeros w => some ⟨w.eval a,0⟩
  | .getR i => do
    let j ← select (i.eval a) casesR
    return word 64 (r j)
  | .getZ i => some (word 2048 (r (33+i.eval a)))
  | .getV i w => vRead (i.eval a) (w.eval a)
  | .slice x hi lo => do
    RegisterBody.slice (← x.eval r a casesR vRead) (hi.eval a) (lo.eval a)
  | .extend x w => do
    RegisterBody.extend (← x.eval r a casesR vRead) (w.eval a)
  | .updateLow x hi lo v => do
    RegisterBody.updateLow (← x.eval r a casesR vRead) (hi.eval a) (lo.eval a) (← v.eval r a casesR vRead)
  | .unpack64 x | .fixed x => do
    let v ← x.eval r a casesR vRead
    guard (v.width = 64)
    return v
  | .small x => do
    let v ← x.eval r a casesR vRead
    guard (v.width ≤ 64)
    return v

inductive Outcome where
  | result (v : Word)
  | r (i x : Nat)
  | z (i x : Nat)
  | skip
  deriving DecidableEq, Repr

/-- Projection to the caller's ordered write list. In particular, discarding
an XZR write is a different outcome from an idempotent ordinary write. -/
def Outcome.writes : Outcome → Option (List (Nat × Nat))
  | .result _ => none
  | .r i x => some [(i,x)]
  | .z i x => some [(33+i,x % 2^128)]
  | .skip => some []

def Body.run (m : Model) (r : Registers) (a : Args) (sub : Subcall) :
    Body → Option Outcome
  | .check g more => if g.eval a then more.run m r a sub else none
  | .branch g yes no => if g.eval a then yes.run m r a sub else no.run m r a sub
  | .result x => do return .result (← x.eval r a m.read sub)
  | .setR i b => do
    let j ← select (i.eval a) m.write
    let v ← b.eval r a m.read sub
    guard (v.width = 64)
    return .r j v.bits
  | .setZ i b => do
    let v ← b.eval r a m.read sub
    guard (v.width = 2048)
    return .z (i.eval a) v.bits
  | .skip => some .skip

def readV (m : Model) (r : Registers) : Subcall := fun i w => do
  let .result v ← m.vRead.run m r ⟨i,w,0,0,false,128,false⟩ (fun _ _ => none) | none
  return v

def run (m : Model) (r : Registers) (a : Args) (body : Model → Body) :=
  (body m).run m r a (readV m r)

end NiuePay.RegisterBody
