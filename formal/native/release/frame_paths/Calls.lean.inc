import Lean
import Std.Tactic.BVDecide
@0@set_option maxRecDepth 65536
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
@1@@2@
run_cmd checkCoreAxioms `@3@ true
