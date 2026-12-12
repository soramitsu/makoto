import PairFirstReadParsed
import ControlRun
import ReadExecution

open Windows
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 50000000

-- A normal execution consumes the indicated reads, permits the first two
-- allocations and reaches ExitProcess without calling WriteFile.
def PairNormal (first second : Input) (x y : Nat) : Prop :=
  checkedRun true 2 {parsed with scenario := {input := [first, second]}} (initial parsed) 4096 =
    some (.inl ⟨[], (x + 256 - y) % 256, [], []⟩)

theorem checked_pair_bytes (x y : Nat) :
    PairNormal (.byte (x % 256)) (.byte (y % 256)) (x % 256) (y % 256) := by
  unfold PairNormal
  cbv <;> congr 3 <;> omega
