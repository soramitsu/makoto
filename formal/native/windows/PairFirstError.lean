import Pair
import ReadExecution

open Windows
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 50000000

-- A fatal first read exits without requesting the second event.
theorem pairFirstError (e : Nat) (h38 : e % 2^32 ≠ 38) (h109 : e % 2^32 ≠ 109) :
    Checks program { input := [.error (e % 2^32)] } readFailure := by
  apply checks_symbolic parsed_eq
  execute_entry
  rfl
