import PairReads
open Windows
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000

-- Require the exported proofs at their full types, including arbitrary tails.
example : ∀ xs : List (Fin 256), Checks program (pairStream xs) (pairExpected xs) :=
  pair_stream_entry
example : ∀ first : ReadEvent, PairReads program first := pair_read_entry

-- A failed diagnostic cannot turn the read failure into a successful exit.
example : Checks program {input := [.byte 255, .error 5], writes := [.failure]}
    ⟨[], 1, [], []⟩ := by
  apply checks_of_observe
  decide +kernel

-- No block is live on failure of the first allocation. On the second
-- failure the first block survives, even if stderr stops after seven bytes.
example : Checks program {input := [.byte 1, .byte 2], failAllocationAt := some 0}
    ⟨[], 1, "scratch_bytes allocation failed\n".toList.map Char.toNat, []⟩ := by
  apply checks_of_observe
  decide +kernel

example : Checks program
    {input := [.byte 1, .byte 2], failAllocationAt := some 1, failAfter := some 7}
    ⟨[], 1, "scratch".toList.map Char.toNat, [4]⟩ := by
  apply checks_of_observe
  decide +kernel
