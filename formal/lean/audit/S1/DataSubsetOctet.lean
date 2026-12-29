import DataSubsetRows
import OctetComplete

/-! Reuse the checked Windows Octet rows, with the boundary checked on
    its own and also in the reader's call closure. -/
namespace Makoto.S1.Raw.Full.Goal.Cert.Octet
open Schema
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem covered : Subset.cover program [[5],[5,6]] = true := by cbv

theorem replayed [Meaning] : (∀ q, Represents core q ↔ q = program) ∧ Package.Correct program :=
  Subset.rowsCorrect (k := 256) decoded covered checkedTable

#print axioms covered
#print axioms replayed
end Makoto.S1.Raw.Full.Goal.Cert.Octet
