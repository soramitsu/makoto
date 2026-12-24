import OpenLoansEvidence
import CoreVCNativeShortWire

namespace Makoto.S1.CoreVC.Native.OpenLoans
open Bridge NativeProof EvidenceReplay
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def observedHints (s : Input) (ws : List Weights) :=
  {s.hints with difference := fun _ ms => (ws.map List.length).contains ms.length}

theorem direct_check {k : OpenCore.Model} {base : Bytes} {g : Goal} {r : Receipt}
    {p : Verify.Plan} {s : Input} {ws : List Weights}
    (sizes : base.length = 32 ∧ r.digest.length = 32)
    (wire : EvidenceWire.canonical (direct (r.expected base g) ws) = some r.bytes)
    (limit : r.bytes.length ≤ EvidenceSource.byteLimit)
    (compiled : Verify.compile p g = some s)
    (visits : MixedVisitLimits.eligible s.claim s.ps = true)
    (matrix : ShortWire.verify s.kernelFuel
      (prepare s.ctx.ds s.claim s.ps s.depth (observedHints s ws) s.fuel) ws = some ()) :
    one k base g r p = true ∧ original r.bytes = some (direct (r.expected base g) ws) := by
  have routed : original r.bytes = some (direct (r.expected base g) ws) := by
    have read := EvidenceRoundtrip.read_canonical _ _ sizes.1 sizes.2 wire
    unfold original
    rw [read]
    rfl
  refine ⟨?_,routed⟩
  have h : hints r s = {s with hints := observedHints s ws} := by
    rw [hints,routed]
    simp [direct,observedHints]
  rw [one,compiled,Option.bind_some,h]
  change (MixedReceipt.replayPrepared
    (MixedGoal.prepareSource s.ctx.ds s.claim s.ps s.depth .disabled (observedHints s ws) s.fuel)
    k s.kernelFuel original (r.expected base g) r.bytes).isSome = true
  rw [prepared _ _ _ _ _ _ visits,ShortWire.replay routed wire limit matrix]
  rfl

#print axioms direct_check
end Makoto.S1.CoreVC.Native.OpenLoans
