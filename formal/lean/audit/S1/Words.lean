import Makoto.Prelude
import Control

namespace Makoto.S1

inductive Ty where
  | u8 | u16 | u32 | u64 | usize | i8 | i16 | i32 | i64 | u128 | i128
  deriving DecidableEq, BEq

def Ty.bits : Ty → Nat
  | .u8 | .i8 => 8
  | .u16 | .i16 => 16
  | .u32 | .i32 => 32
  | .u64 | .i64 | .usize => 64
  | .u128 | .i128 => 128

def Ty.signed : Ty → Bool
  | .i8 | .i16 | .i32 | .i64 | .i128 => true
  | _ => false

def Ty.min (t : Ty) : Int := if t.signed then -(2^(t.bits-1)) else 0
def Ty.max (t : Ty) : Int := t.min + 2^t.bits - 1
def Ty.Fits (t : Ty) (x : Int) : Prop := t.min ≤ x ∧ x ≤ t.max
instance (t : Ty) (x : Int) : Decidable (t.Fits x) := by unfold Ty.Fits; infer_instance

def Ty.wrap (t : Ty) (x : Int) : Int := (x - t.min) % 2^t.bits + t.min

theorem Ty.wrap_fits (t : Ty) (x : Int) : t.Fits (t.wrap x) := by
  have pos : (0:Int) < 2^t.bits := by cases t <;> decide
  have := Int.emod_nonneg (x - t.min) (show (2:Int)^t.bits ≠ 0 by omega)
  have := Int.emod_lt_of_pos (x - t.min) pos
  unfold Ty.Fits Ty.wrap Ty.max
  omega

inductive Binary where
  | add | sub | mul | addWrap | subWrap | mulWrap | div | rem
  | shl | shlWrap | shr | bitAnd | bitOr | bitXor
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, BEq

inductive Scalar where
  | num (ty : Ty) (x : Int)
  | flag (x : Bool)
  deriving DecidableEq

structure Site where
  item : Nat
  index : Nat

def Site.fault (s : Site) (k : String) : Fault := ⟨s.item,s.index,k,1⟩

def checked (s : Site) (t : Ty) (x : Int) : Except Fault Scalar :=
  if t.Fits x then .ok (.num t x) else .error (s.fault "overflow")

/-- Count and fit have separate fault identities. Never compute an
unbounded shift before checking its count. -/
def binary (s : Site) (op : Binary) (t : Ty) (x y : Int) : Except Fault Scalar :=
  match op with
  | .add => checked s t (x + y)
  | .sub => checked s t (x - y)
  | .mul => checked s t (x * y)
  | .addWrap => .ok (.num t (t.wrap (x+y)))
  | .subWrap => .ok (.num t (t.wrap (x-y)))
  | .mulWrap => .ok (.num t (t.wrap (x*y)))
  | .div | .rem =>
    if y = 0 ∨ (t.signed = true ∧ x = t.min ∧ y = -1) then .error (s.fault "div_zero")
    else .ok (.num t (if op = .div then x.tdiv y else x.tmod y))
  | .shl | .shlWrap | .shr =>
    if y < 0 ∨ y ≥ (t.bits : Int) then .error (s.fault "shift")
    else if op = .shl then checked s t (x * pow2 y)
    else if op = .shlWrap then .ok (.num t (t.wrap (x * pow2 y)))
    else .ok (.num t (x / pow2 y))
  | .bitAnd => .ok (.num t (band t.bits t.signed x y))
  | .bitOr => .ok (.num t (bor t.bits t.signed x y))
  | .bitXor => .ok (.num t (bxor t.bits t.signed x y))
  | .eq => .ok (.flag (decide (x = y)))
  | .ne => .ok (.flag (decide (x ≠ y)))
  | .lt => .ok (.flag (decide (x < y)))
  | .le => .ok (.flag (decide (x ≤ y)))
  | .gt => .ok (.flag (decide (x > y)))
  | .ge => .ok (.flag (decide (x ≥ y)))

/-- Domain clauses at a binary instruction in emission order. Nonnegative
shift counts follow from the type of the right operand. -/
def obligations (t : Ty) (x y : Int) : Binary → List (String × Prop)
  | .add => [("overflow", t.Fits (x+y))]
  | .sub => [("overflow", t.Fits (x-y))]
  | .mul => [("overflow", t.Fits (x*y))]
  | .div | .rem => [("div_zero", y ≠ 0 ∧ (t.signed = true → ¬ (x = t.min ∧ y = -1)))]
  | .shl => [("shift", y < t.bits), ("overflow", t.Fits (x * pow2 y))]
  | .shr | .shlWrap => [("shift", y < t.bits)]
  | _ => []

def passed (gs : List (String × Prop)) := ∀ g ∈ gs, g.2

def countTyped (op : Binary) (y : Int) : Prop :=
  match op with
  | .shl | .shlWrap | .shr => 0 ≤ y
  | _ => True

private theorem ok_if (b : Prop) [Decidable b] (x y : Except Fault Scalar) :
    (∃ v, (if b then x else y) = .ok v) ↔
    (b ∧ ∃ v, x = .ok v) ∨ (¬b ∧ ∃ v, y = .ok v) := by
  by_cases h : b <;> simp [h]

theorem binary_domain (s : Site) (op : Binary) (t : Ty) (x y : Int) (typed : countTyped op y) :
    passed (obligations t x y op) ↔ ∃ v, binary s op t x y = .ok v := by
  cases op <;> simp [passed, obligations, binary, checked, ok_if] <;>
    simp only [countTyped] at typed <;> grind

example : binary ⟨1,2⟩ .shl .u8 128 8 = .error ⟨1,2,"shift",1⟩ := by rfl
example : binary ⟨1,2⟩ .shl .u8 128 1 = .error ⟨1,2,"overflow",1⟩ := by rfl
example : binary ⟨1,3⟩ .rem .i128 (-(2^127)) (-1) = .error ⟨1,3,"div_zero",1⟩ := by rfl
example : binary ⟨1,4⟩ .div .i128 (-7) 2 = .ok (.num .i128 (-3)) := by rfl

end Makoto.S1
