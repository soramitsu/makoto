import ControlBounds
import CopyCandidate
set_option linter.unusedVariables false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open Norito.Release.Bounds Norito.Native.Flow
-- Count linked instructions through RET. The only allowed ABI call is returning memcpy.
def lengthToRet (read : Nat → Option Transfer) (taken : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | n+1, pc => do
    match ← read pc with
    | .ret => return 1
    | .go d => return (← lengthToRet read taken n d) + 1
    | .choose a b => return (← lengthToRet read taken n (if taken pc then b else a)) + 1
    | _ => none

