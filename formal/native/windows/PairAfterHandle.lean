import Pair
import ReadExecution

open Windows
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 50000000

theorem pairAfterHandle : PairSecond program (.error 38) 23 := by
  check_fallback_reads parsed_eq
