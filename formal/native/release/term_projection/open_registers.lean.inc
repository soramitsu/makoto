import FrameOpenCalls
import Std.Tactic.BVDecide
namespace Norito.Release.OpenRegisters
open Norito.Release.FrameOpen Norito.Release.FramePrimitives
set_option linter.unusedVariables false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
def callPc : Nat := @0@
def calleePc : Nat := @1@
def callStack : Int := -96
structure Handoff where
  taken : Bool
  destination : BitVec 64
  source : BitVec 64
  length : BitVec 64
def capture (input schema capacity schemaLen used align tag layout size checksum allPaddingZero actualCRC : BitVec 64) : Handoff :=
@2@

theorem selected (input schema capacity schemaLen used align tag layout size checksum allPaddingZero actualCRC : BitVec 64)
    (abi : validABI input schema capacity schemaLen tag layout allPaddingZero = true) :
    let args := capture input schema capacity schemaLen used align tag layout size checksum allPaddingZero actualCRC
    let start := offsetValue (layout.setWidth 32) align
    let active := called input schema capacity schemaLen used align tag layout size checksum allPaddingZero actualCRC
    (args.taken == active && (!active || (args.destination == 0 && args.source == input+start && args.length == used-start))) = true := by
  dsimp only
  rw [calls _ _ _ _ _ _ _ _ _ _ _ _ abi]
  unfold capture needs offsetValue validABI at *
  bv_decide (config := {binaryProofs := false,trimProofs := false,timeout := 900})

end Norito.Release.OpenRegisters
