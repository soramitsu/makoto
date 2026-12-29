import ScalarHostEntry
import CoreVCStructuredReceipt

/-! A structured main may also contribute its own goals. These
    include conditionals, arithmetic and ranked loops and calls with
    preconditions. The package theorem keeps the complete call trace. -/

namespace Makoto.S1.ScalarHost
open NativeProof RuntimeRefinement RuntimeTrace RuntimeMachine HostMatrixSource
open EvidenceReplay DirectAffineGoal
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Bridge CoreVC CoreVC.Native CoreVC.Native.Published Windows

def structured : Route where
  generate := Structured.regenerate
  suggest := Mixed.suggest
  correct := fun p => Structured.Complete p (Mixed.ranks p) ∧ Structured.Verified p
  prove := fun _ _ regen valid =>
    ⟨(Structured.complete regen valid).2.1,
      Structured.history (Structured.sound regen valid)⟩

theorem structuredTotal {calls : RuntimeRefinement.Calls} {prelude : Bytes} {x : Package}
    (src : Source calls) (ok : Released structured calls prelude x) :
    (∃ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p) ∧
    ∀ p, CoreBytes.Projected (Verify.packBytes x.core) Schema.decode p →
      Structured.Complete p (Mixed.ranks p) ∧ Structured.Verified p :=
  total src ok

run_cmd do
  checkNativeProofAxioms ``structuredTotal

end Makoto.S1.ScalarHost
