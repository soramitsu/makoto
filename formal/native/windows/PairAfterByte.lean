import PairExecution

open Windows
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 50000000

theorem pairAfterByte (x : Nat) : PairSecond program (.byte (x % 256)) (x % 256) := by
  refine pair_second (pair_one_byte x) (pair_two_bytes x) ?_ ?_ ?_
  · apply checks_symbolic parsed_eq
    execute_entry
    congr 1
    omega
  · apply checks_symbolic parsed_eq
    execute_entry
    congr 1
    omega
  · intro e h38 h109
    apply checks_symbolic parsed_eq
    execute_entry
    rfl
