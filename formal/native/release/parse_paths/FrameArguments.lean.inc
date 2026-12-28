import Lean
import Std.Tactic.BVDecide
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
@0@namespace OpenReaderAudit
@1@
run_cmd checkCoreAxioms `openReaderLoans true
end OpenReaderAudit
