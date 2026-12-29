import Lean
import Std.Tactic.BVDecide
namespace ParseArguments
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
@0@@1@
run_cmd checkCoreAxioms `ParseArguments.literalCase true
end ParseArguments
