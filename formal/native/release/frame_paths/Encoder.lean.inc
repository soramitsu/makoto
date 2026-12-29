import SealFrame
import Lean
namespace EncoderSeal
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def base := @0@
def raw : Array Nat := #@1@
def callIndex := @2@
def targetPC := SealFrame.start
@3@
@4@
end EncoderSeal
open SealPaths.Audit
open Lean in
run_cmd do
  let allowed := (← collectAxioms ``SealFrame.nativeReturns) ++ #[`propext,`Classical.choice,`Quot.sound]
  for ax in ← collectAxioms ``EncoderSeal.nativeReturns do
    unless allowed.contains ax do throwError "unexpected dependency {ax}"
  checkCoreAxioms ``EncoderSeal.shape false
  checkCoreAxioms ``EncoderSeal.stuckCall false
#print axioms EncoderSeal.nativeReturns
