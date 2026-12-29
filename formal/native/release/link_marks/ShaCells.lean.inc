import StoreEffects
open Norito.Release.StoreEffects
namespace ShaMutationBytes
def cell (word : Nat) (p : W) : Option (BitVec 8) := do
  let some s ← decode word | none
  let r (i : Nat) : W := if i=0 then 4096 else if i=1 then 8192 else 85
  return execute s r (fun _ => 0) 16384 (fun _ => 0) p
@0@@1@end ShaMutationBytes
