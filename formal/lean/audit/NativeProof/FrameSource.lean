-- Generated from the production interpreter by runtime_frames.py.
import audit.NativeProof.TypeErasure

namespace NativeProof.RuntimeFrame
open TypeErasure

abbrev Slots := Array (Option Value)

def read (s : Slots) (i : Nat) : Option Value := (s[i]?).join

/-- Successful plain local writes. The caller establishes an in-range
destination as in the validated production body. -/
def put (s : Slots) (d : Nat) (v : Value) : Option Slots :=
  if d < s.size then some (s.setIfInBounds d (some v)) else none

/-- Unprojected or singly-indexed load. A production checked index is a
nonnegative host usize, and each kernel array element has type u64. -/
def atPlace (s : Slots) (p : CoreExec.Place) : Option Value := do
  let root ← read s p.var
  match p.index with
  | none => return root
  | some idx =>
    let .number _ i ← read s idx | none
    let .words xs := root | none
    return .number .word (← xs[i]?)

/-- The projected index is read from the old frame. A failed lookup
performs no prior store in the kernel's one-projection fragment. -/
def writeAt (s : Slots) (p : CoreExec.Place) (v : Value) : Option Slots := do
  match p.index with
  | none => put s p.var v
  | some idx =>
    let .number _ i ← read s idx | none
    let .words xs ← read s p.var | none
    guard (i < xs.length)
    let .number _ n := v | none
    put s p.var (.words (xs.set i n))

def boundsValue (i : Int) (n : Nat) : Option Value :=
  if i < 0 ∨ i ≥ (n : Int) then none else some (.number .size i.toNat)

def wrongBounds (i : Int) (n : Nat) : Option Value :=
  if i < 0 ∨ i > (n : Int) then none else some (.number .size i.toNat)

end NativeProof.RuntimeFrame
