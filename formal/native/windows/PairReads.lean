import PairAfterEof
import PairAfterByte
import PairAfterHandle
import PairAfterPipe
import PairFirstError

open Windows

theorem pair_read_entry : ∀ first : ReadEvent, PairReads program first :=
  pair_all_reads pairAfterEof pairAfterByte pairAfterHandle pairAfterPipe pairFirstError

#print axioms pair_read_entry

-- Exercise both EOF aliases, unsigned boundary codes, early exit and
-- the fact that further errors on the tape cannot change a completed run.
example : Checks program { input := [.error 38, .error 109] } ⟨[], 16, [], []⟩ :=
  pair_read_entry (.error 38) (.error 109) []

example : Checks program { input := [.error 0] } readFailure :=
  pair_read_entry (.error 0) []

example (tail : List Input) :
    Checks program { input := .byte 255 :: .error 4294967295 :: tail } readFailure :=
  pair_read_entry (.byte 255) (.error 4294967295) tail

example : Checks program { input := [.error 109, .byte 255, .error 5] } ⟨[], 24, [], []⟩ :=
  pair_read_entry (.error 109) (.byte 255) [.error 5]
