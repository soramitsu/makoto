import Blocks
import ReadSchedules

namespace Windows

-- GetLastError returns a DWORD. Only the low 32 bits are defined.
-- The register contains an eight-bit tag and a 128-bit payload. Match
-- the literal 2^136 because CBV has already evaluated the exponent.
@[cbv_eval] theorem unpackKnown32 (n : Nat) :
    unpack ((n * 256 + 128 + 32) % 87112285931760246646623899502532662132736) =
      .knownLow 32 (n % 2^128) := by
  rw [Nat.add_assoc, Nat.mul_comm n]
  change unpack ((256 * n + 160) % (256 * 2^128)) = _
  unfold unpack
  simp only [Nat.shiftRight_eq_div_pow, show 2^8 = 256 from rfl, Nat.mod_mul_right_mod,
    Nat.mul_add_mod, Nat.mod_mul_right_div_self, Nat.mul_add_div (by decide : 0 < 256)]
  rfl

example (e : Nat) : getReg (setReg 0 0 (.knownLow 32 (e % 4294967296))) 0 =
    .knownLow 32 (e % 4294967296) := by cbv

theorem checks_symbolic {file : Option Image} {p : Image} {cfg : Scenario} {goal : Observation}
    (link : file = some p) (h : Finishes {p with scenario := cfg} (initial p) goal) :
    Checks file cfg goal :=
  ⟨p, link, h, fun _ other => unique other h⟩

-- Each of EOF, ERROR_HANDLE_EOF and ERROR_BROKEN_PIPE selects 23 on
-- the first read. Execute all three paths separately on the linked PE.
macro "check_fallback_reads " link:term : tactic =>
  `(tactic| (
    apply pair_second
    · apply checks_of_observe
      decide +kernel
    · intro y
      apply checks_symbolic $link
      execute_entry
      congr 1
      omega
    · apply checks_of_observe
      decide +kernel
    · apply checks_of_observe
      decide +kernel
    · intro e h38 h109
      apply checks_symbolic $link
      execute_entry
      rfl))

end Windows
