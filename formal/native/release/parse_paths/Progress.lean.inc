import ParseArguments
import Utf8Complete
import Crc16Progress
import ControlBounds
import Lean
namespace ParseProgress
open Norito.Release.Bounds Norito.Native.Flow
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def claimOf {p : Prop} (_ : p) := p
def Loans := claimOf ParseArguments.literalCase
def UTF := claimOf Norito.Release.Utf8Progress.validatorTerminates
def CRC := claimOf Norito.Release.Crc16.prefixReturns
def Child (p d : Nat) := ((p = @0@ ∧ d = @1@ ∧ UTF) ∨
  (p = @2@ ∧ d = @3@ ∧ CRC)) ∧ Loans
def raw : Array Nat := #@4@
def start := @5@
def head := @6@
def env : Env := ⟨#[@1@,@3@],#[],#[],#[]⟩
@7@
@8@
@9@
theorem nativeReturns : Done start ∧ Loans := ⟨p@5@,ParseArguments.literalCase⟩
theorem frozenCountRejected : matchShape (raw.set! @10@ @11@) start head = none := by decide +kernel
end ParseProgress
open Lean in
run_cmd do
  ParseArguments.checkCoreAxioms ``ParseArguments.literalCase true
  let deps := (← collectAxioms ``ParseArguments.literalCase) ++ #[`propext,`Classical.choice,`Quot.sound]
  for ax in ← collectAxioms ``ParseProgress.nativeReturns do
    unless deps.contains ax do throwError "unexpected axiom {ax}"
  ParseArguments.checkCoreAxioms ``ParseProgress.frozenCountRejected false
#print axioms ParseProgress.nativeReturns
