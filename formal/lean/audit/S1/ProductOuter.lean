import ProductRows

namespace Makoto.S1.Raw.Full.Goal.Cert.Product
open NativeProof
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem outer0_invoked : MixedReceipt.invoke Steps.checker 16384 outer0 (unitWeights outer0) = true := by
  decide +kernel

theorem outer1_invoked : MixedReceipt.invoke Steps.checker 16384 outer1 (unitWeights outer1) = true := by
  decide +kernel

end Makoto.S1.Raw.Full.Goal.Cert.Product
