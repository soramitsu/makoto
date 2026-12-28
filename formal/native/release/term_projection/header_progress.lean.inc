import HeaderGuardsPadded
import HeaderGuardsPlain
import Transitive
import Lean
namespace HeaderProgress
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def start := @0@
def raw : Array Nat := #[@1@]
def wordEntry := @2@
def wordBound := @3@
def headerEnv : Norito.Native.Flow.Env := ⟨#[@2@],#[@4@],#[],#[]⟩
@5@
def WordReturns := ∀ picks, Norito.Release.Bounds.runs
  (Norito.Release.Bounds.program env false imageTable) picks wordBound [wordEntry] = true
theorem calleeReturns : WordReturns := entryFinishes wordEntry wordBound (by decide +kernel)
@6@
@7@
theorem stuckEntry : trace (raw.set! 0 0x14000000) 3 start [] = none := by decide +kernel
end HeaderProgress
#print axioms HeaderProgress.Padded.entryReturns
