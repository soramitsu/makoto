/- Pair supplies the complete linked executable, the checked image equality
   and the concrete EOF theorem. The same proof runs for both architectures. -/
import Pair
import ReadExecution

open Windows
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 50000000

-- Normalizing the operands modulo 256 makes their range available during
-- evaluation of ReadFile, packed register updates and EOF comparisons.
theorem pair_one_byte (x : Nat) :
    Checks program { input := [.byte (x % 256), .eof] }
      ⟨[], (x % 256 + 256 - 7) % 256, [], []⟩ := by
  apply checks_symbolic parsed_eq
  execute_entry
  congr 1
  omega

theorem pair_two_bytes (x y : Nat) :
    Checks program { input := [.byte (x % 256), .byte (y % 256)] }
      ⟨[], (x % 256 + 256 - y % 256) % 256, [], []⟩ := by
  apply checks_symbolic parsed_eq
  execute_entry
  congr 1
  omega

theorem pair_stream_entry (input : List (Fin 256)) :
    Checks program (pairStream input) (pairExpected input) := by
  refine pair_all_streams entry ?_ ?_ input
  · intro x hx
    simpa only [Nat.mod_eq_of_lt hx] using pair_one_byte x
  · intro x y hx hy
    simpa only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using pair_two_bytes x y

#print axioms pair_stream_entry
