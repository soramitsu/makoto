import audit.Norito.SliceDistance
import Lean
import Std.Tactic.BVDecide
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
theorem loans @0@ = true := by
  bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 300})
@1@
run_cmd checkCoreAxioms `loans true
