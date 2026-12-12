import PairBytes

open Windows
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 50000000

theorem checked_pair_byte_handle (x : Nat) :
    PairNormal (.byte (x % 256)) (.error 38) (x % 256) 7 := by
  unfold PairNormal
  cbv <;> congr 3 <;> omega

theorem checked_pair_handle_byte (y : Nat) :
    PairNormal (.error 38) (.byte (y % 256)) 23 (y % 256) := by
  unfold PairNormal
  cbv <;> congr 3 <;> omega
