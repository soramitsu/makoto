/- The first read determines the octet result. The remaining input may
   include further bytes, EOF or any Windows error code. -/
import Stream
import ReadExecution

open Windows
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
set_option cbv.maxSteps 50000000

private theorem fatal_read (e : Nat) (h38 : e % 2^32 ≠ 38) (h109 : e % 2^32 ≠ 109) :
    Checks program { input := [.error (e % 2^32)] } readFailure := by
  apply checks_symbolic parsed_eq
  execute_entry
  rfl

theorem octet_read_entry (first : ReadEvent) (tail : List Input) :
    Checks program { input := first.input :: tail }
      (octetResult first.input (first.value 77)) :=
  octet_all_reads entry octet_byte eof_38 eof_109 fatal_read first tail

#print axioms octet_read_entry
