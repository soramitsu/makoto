import ProductRows

namespace Makoto.S1.Raw.Full.Goal.Cert.Product
open NativeProof
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem inner0_invoked : MixedReceipt.invoke Steps.checker 16384 inner0 (unitWeights inner0) = true := by
  decide +kernel

end Makoto.S1.Raw.Full.Goal.Cert.Product
