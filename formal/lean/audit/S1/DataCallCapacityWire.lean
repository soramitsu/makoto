import DataCallCapacity
import DataCertSteps

/-! Canonical bytes include both heap declarations, every precondition
    and postcondition, the two branches and their operands. -/
namespace Makoto.S1.Raw.Full.Calls.Separation.Generic
open Schema Goal
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
namespace Capacity
open Exchange (span byte wordTy dst)

def wire : List UInt8 :=
  match Windows.CoreBytes.encode 256 (Schema.encode p) with
  | some (n,x) => Cert.Steps.unpack n x
  | none => []

theorem decoded : decodeAt 256 wire = some p := by evaluate

#print axioms decoded

end Capacity
end Makoto.S1.Raw.Full.Calls.Separation.Generic
