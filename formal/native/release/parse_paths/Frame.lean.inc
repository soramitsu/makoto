import Transitive
import Crc64Progress
import OpenReaderLoans
import Lean
namespace OpenFrame
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def start := @5@
def head := @6@
def raw : Array Nat := #@4@
def env : Norito.Native.Flow.Env := ⟨#[@1@,@3@],#[],#[],#[]⟩
@7@
@8@
def Loans := claimOf openReaderLoans
def HeaderReturns := ∀ picks, Norito.Release.Bounds.runs
  (Norito.Release.Bounds.program _root_.env false imageTable) picks @13@ [@1@] = true
theorem headerReturns : HeaderReturns := entryFinishes @1@ @13@ (by decide +kernel)
def Child (pc dest : Nat) := ((pc = @0@ ∧ dest = @1@ ∧ HeaderReturns) ∨
  (pc = @2@ ∧ dest = @3@ ∧ claimOf Norito.Release.Crc64Progress.helperReturns)) ∧ Loans
@12@
@9@
theorem nativeReturns : Done start ∧ Loans := ⟨p@5@,openReaderLoans⟩
theorem frozenCountRejected : paddingShape (raw.set! @10@ @11@) start head = none := by decide +kernel
end OpenFrame
open OpenReaderAudit
open Lean in
run_cmd do
  checkCoreAxioms ``openReaderLoans true
  let deps := (← collectAxioms ``openReaderLoans) ++ #[`propext,`Quot.sound,`Classical.choice]
  for ax in ← collectAxioms ``OpenFrame.nativeReturns do
    unless deps.contains ax do throwError "unexpected dependency {ax}"
  checkCoreAxioms ``OpenFrame.frozenCountRejected false
#print axioms OpenFrame.nativeReturns
