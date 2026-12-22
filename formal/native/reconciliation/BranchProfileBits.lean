import BranchProfileGateCode
import CarryBodyObserved

/-! The guard reads PMSIDR.PBT, converts the fixed bit to lbits, then
tests it with the model's zIsZero. Relate both projected primitives to
the independently read helper bodies. A runtime word here models the
length and the nonnegative GMP payload. The scratch cells are owned
and initialized. Integer conversions and GMP bit reads are exact for
the one-bit arguments of this path. -/
namespace NiuePay.BranchProfileBits
open CarryBody CarryBody.Observed
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

def source (rows : Rows) : Option Expr := do
  let ["function IsZero(","x",") = (","x"," == sail_zeros('","n","))"] :: _ := rows | none
  return .eq .carry (.zeros (.len .carry))

def bit : Expr := .convert .fixedCarry 1

theorem src : source helpers = some (.eq .carry (.zeros (.len .carry))) := by decide +kernel

theorem tgt :
    C.isZero zIsZero bit = some (.eq bit (.zeros (.len bit))) := by decide +kernel

/-- Length and GMP payload. Runtime integer operations are defined on
mathematical natural numbers for this bounded call. -/
structure Word where
  len : Nat
  data : Nat

def safeShift (x n : Nat) : Nat := if n ≥ 64 then 0 else x >>> n

def convert (value width : Nat) : Word :=
  ⟨width, value &&& safeShift (2^64-1) (64-width)⟩

def zeros (width : Nat) : Word := ⟨width,0⟩

def eqBits (a b : Word) : Option Bool := do
  guard (a.len == b.len)
  for i in List.range a.len do
    if a.data.testBit i != b.data.testBit i then return false
  return true

def runtime (x : Word) := eqBits x (zeros x.len)

def run (expr : Option Expr) (v : Nat) :=
  expr.map (eval ⟨1,0,0,v⟩)

theorem runtimeBit (b : Bool) :
    (convert b.toNat 1).len = 1 ∧ (convert b.toNat 1).data = b.toNat ∧
    runtime (convert b.toNat 1) = some (!b) := by
  cases b <;> decide +kernel

theorem helpersAgree (b : Bool) :
    run (source helpers) b.toNat = some (.flag (!b)) ∧
    run (C.isZero zIsZero bit) b.toNat = (runtime (convert b.toNat 1)).map Value.flag := by
  rw [src,tgt,(runtimeBit b).2.2]
  cases b <;> decide +kernel

open BranchProfile (Memory Step primitive read)

def checkC (i : Nat) (b : Bool) : Step BranchProfile.Value := do
  let .unit ← primitive .recreate [.ref i] | failure
  let .unit ← primitive .convert [.ref i,.fixed b,.one,.bit true] | failure
  primitive .isZero [← read i]

def answer : Value → Option BranchProfile.Value
  | .flag b => some (.bit b)
  | _ => none

theorem primitiveBit (s : Memory) (i : Nat) (b : Bool) :
    ((primitive .isZero [.fixed b]).run s).map Prod.fst =
      (run (source helpers) b.toNat).bind answer ∧
    ((checkC i b).run s).map Prod.fst = (run (C.isZero zIsZero bit) b.toNat).bind answer ∧
    (checkC i b).run s = some (.bit (!b),
      {s with env := (i,.bits b)::(i,.unset)::s.env}) := by
  rw [(helpersAgree b).1,(helpersAgree b).2,(runtimeBit b).2.2]
  simp [checkC,primitive,BranchProfile.put,BranchProfile.read,answer]

open BranchProfileGateCode BranchProfileGuards

theorem pbt (x : Nat) (s : Memory) (i : Nat) :
    let b := ranges.pbt.read x != 0
    let v := shifts.pbt.read x
    let expected := (runtime (convert v 1)).map BranchProfile.Value.bit
    ((primitive .isZero [.fixed b]).run s).map Prod.fst = expected ∧
    ((checkC i b).run s).map Prod.fst = expected ∧
    run (source helpers) (ranges.pbt.read x) =
      run (C.isZero zIsZero bit) (shifts.pbt.read x) ∧
    runtime (convert (shifts.pbt.read x) 1) = some (ranges.pbt.read x == 0) := by
  dsimp only
  rw [← field fields.2.2.2]
  have h : ranges.pbt.read x < 2 := Nat.mod_lt _ (by decide)
  have bitval : ∃ b : Bool, ranges.pbt.read x = b.toNat := by
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl h0 => exact ⟨false, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)⟩
    | inr h1 => exact ⟨true,h1⟩
  obtain ⟨b,hb⟩ := bitval
  have lift : (b.toNat != 0) = b := by cases b <;> decide +kernel
  rw [hb,lift,(primitiveBit s i b).1,(primitiveBit s i b).2.1,
    (helpersAgree b).1,(helpersAgree b).2,(runtimeBit b).2.2]
  cases b <;> decide +kernel

def changed : C.Proc := { zIsZero with body := zIsZero.body.set 10 ["zcbz357"," = eq_bits(","zx",", ","zx",");"] }

theorem wrongTest :
    run (C.isZero changed bit) 1 ≠ run (source helpers) 1 := by decide +kernel

theorem wrongWidth :
    runtime (convert 1 0) ≠ runtime (convert 1 1) := by decide +kernel

#print axioms src
#print axioms tgt
#print axioms runtimeBit
#print axioms helpersAgree
#print axioms primitiveBit
#print axioms pbt
#print axioms wrongTest
#print axioms wrongWidth
end NiuePay.BranchProfileBits
