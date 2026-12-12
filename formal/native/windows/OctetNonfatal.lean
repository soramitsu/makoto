/- A byte, EOF or one of the two end-of-file error codes exits without
   writing a diagnostic or consulting any allocation controls. -/
import OctetReadParsed
import ControlRun
import ReadExecution

open Windows
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 50000000

-- ARM64 tests whether all eight low bits are set with BICS.
@[cbv_eval] private theorem byteBics (x : Nat) :
    (255 &&& (x ^^^ 4294967295) = 0) = (x % 256 = 255) := by
  rw [Nat.and_xor_distrib_left, Nat.and_comm 255 x]
  change ((x &&& (2^8 - 1)) ^^^ 255 = 0) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  apply propext
  change (_ % 256 ^^^ 255 = 0) ↔ _
  constructor
  · intro h
    rw [← Nat.xor_zero (x % 256), ← Nat.xor_self 255, ← Nat.xor_assoc, h, Nat.zero_xor]
  · intro h
    rw [h, Nat.xor_self]

private theorem octet_silent_byte (cfg : Scenario) (x : Nat) :
    Checks program {cfg with input := [.byte (x % 256)]} (nextByte (x % 256)) := by
  by_cases hi : x % 256 = 255
  · rw [hi]
    apply quiet_checks parsed_eq
    dsimp only
    decide +kernel
  apply quiet_checks parsed_eq
  cbv

private theorem octet_silent_eof (cfg : Scenario) :
    Checks program {cfg with input := [.eof]} ⟨[], 77, [], []⟩ := by
  apply quiet_checks parsed_eq
  dsimp only
  decide +kernel

private theorem octet_silent_handle (cfg : Scenario) :
    Checks program {cfg with input := [.error 38]} ⟨[], 77, [], []⟩ := by
  apply quiet_checks parsed_eq
  dsimp only
  decide +kernel

private theorem octet_silent_pipe (cfg : Scenario) :
    Checks program {cfg with input := [.error 109]} ⟨[], 77, [], []⟩ := by
  apply quiet_checks parsed_eq
  dsimp only
  decide +kernel

theorem octet_nonfatal (cfg : Scenario) (first : ReadEvent) (tail : List Input)
    (ok : first.value 77 ≠ none) :
    Checks program {cfg with input := first.input :: tail}
      (octetResult first.input (first.value 77)) := by
  cases first with
  | eof => exact (octet_silent_eof cfg).append tail
  | byte b =>
    have done := octet_silent_byte cfg b.val
    rw [Nat.mod_eq_of_lt b.isLt] at done
    exact done.append tail
  | error e =>
    simp only [ReadEvent.value, ReadEvent.input] at ok ⊢
    split at ok
    · rename_i h
      rw [if_pos h]
      rcases h with h | h
      · rw [h]
        exact (octet_silent_handle cfg).append tail
      · rw [h]
        exact (octet_silent_pipe cfg).append tail
    · contradiction

#print axioms octet_nonfatal
