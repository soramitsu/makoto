import StoreEffects
open Norito.Release.StoreEffects
namespace StoreMutations
def addressOf (w : Nat) (r : Nat → W) : Option W := do
  let some s ← decode w | none
  return address s r 0x200
def baseAfter (w : Nat) (r : Nat → W) : Option W := do
  let some s ← decode w | none
  updatedBase s r 0x200
def secondByte (w : Nat) (r : Nat → W) : Option (BitVec 8) := do
  let some s ← decode w | none
  return execute s r (fun _ => 0) 0x200 (fun _ => 0x42) (address s r 0x200 + 8)
theorem indexScale : addressOf @0@ (fun r => if r = @3@ then 3 else if r = @2@ then 0x100 else 0) = some 0x118 ∧ addressOf @1@ (fun r => if r = @3@ then 3 else if r = @2@ then 0x100 else 0) = some 0x103 := by decide +kernel
theorem indexSign : addressOf @4@ (fun r => if r = @7@ then 2147483648 else if r = @6@ then 0x100 else 0) = some 0x80000100 ∧ addressOf @5@ (fun r => if r = @7@ then 2147483648 else if r = @6@ then 0x100 else 0) = some 0xffffffff80000100 := by decide +kernel
theorem pairMode : addressOf @8@ (fun r => if r = 30 then 0xc7 else 0) = some @10@ ∧ addressOf @9@ (fun r => if r = 30 then 0xc7 else 0) = some 0x200 := by decide +kernel
theorem pairSecond : secondByte @8@ (fun r => if r = 30 then 0xc7 else 0) = some 0xc7 ∧ secondByte @11@ (fun r => if r = 30 then 0xc7 else 0) = some 0 := by decide +kernel
theorem postIncrement : baseAfter @12@ (fun _ => 0x100) = some 0x101 ∧ baseAfter @13@ (fun _ => 0x100) = some 0x102 := by decide +kernel
end StoreMutations
