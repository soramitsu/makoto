import DataFuelPairRead

namespace Makoto.S1.Raw.Full.Goal.PairRows.Reader
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 32000000

theorem encoded :
    Windows.CoreBytes.encode 256 (Schema.encode program) = some (pack core) := by evaluate

theorem projected : Schema.decode (Schema.encode program) = some program := by evaluate

theorem decoded : decodeAt 256 core = some program := by
  simp [decodeAt,parsed,encoded,guard,projected]

theorem read : Subset.readCore core = some program := by
  rw [Subset.readExact]
  exact decodeAll_iff.mpr ⟨256,decoded⟩

#print axioms decoded
#print axioms read
end Makoto.S1.Raw.Full.Goal.PairRows.Reader
