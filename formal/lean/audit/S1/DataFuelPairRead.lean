import DataFuelPairData

namespace Makoto.S1.Raw.Full.Goal.PairRows.Reader
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem parsed : jsonAt 256 core = some (Schema.encode program) := by evaluate

#print axioms parsed
end Makoto.S1.Raw.Full.Goal.PairRows.Reader
