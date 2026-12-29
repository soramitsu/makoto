import @0@
import Crc64Progress
import HeaderProgress
import Lean
namespace @1@
open @0@
set_option linter.unusedVariables false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
@2@
def start := @3@
def raw : Array Nat := #@4@
def env : Norito.Native.Flow.Env := ⟨#@5@,#[],#[],#[]⟩
def Child @6@ (hdr schemaHdr : BitVec 64) (schemaValue : BitVec 128) (site : Nat × Nat) : Prop :=
@7@  False
@8@inductive Done @6@ (hdr schemaHdr : BitVec 64) (schemaValue : BitVec 128) : Prop where
@9@theorem nativeReturns @6@ (hdr schemaHdr : BitVec 64) (schemaValue : BitVec 128) (h : valid @10@ = true) : Done @10@ hdr schemaHdr schemaValue := by
  rcases partition @10@ hdr schemaHdr schemaValue h with @11@
@12@theorem crcSelfEdgeRejected : trace env start (raw.set! @13@ 0x14000000) @14@ start fixed@15@ = none := by decide +kernel
end @1@
open @0@.Audit
open Lean in
run_cmd do
  let mut deps := #[`propext,`Quot.sound,`Classical.choice]
  for n in [``@0@.partition,``HeaderGuardsPlain.guards,``HeaderGuardsPadded.guards] do
    checkCoreAxioms n true
    deps := deps ++ (← collectAxioms n)
  for ax in ← collectAxioms ``@1@.nativeReturns do
    unless deps.contains ax do throwError "unexpected axiom {ax}"
  checkCoreAxioms ``@1@.crcSelfEdgeRejected false
#print axioms @1@.nativeReturns
