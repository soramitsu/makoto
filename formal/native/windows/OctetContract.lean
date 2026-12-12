import OctetReads
open Windows
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000

example : ∀ xs : List (Fin 256), Checks program (fromStream xs) (expectedStream xs) :=
  stream_entry
example : ∀ first : ReadEvent, ∀ tail : List Input,
    Checks program {input := first.input :: tail} (octetResult first.input (first.value 77)) :=
  octet_read_entry

-- Check the diagnostic prefix and status when stderr stalls after a short write.
example : Checks program {input := [.error 5], writes := [.limit 4, .limit 0]}
    ⟨[], 1, "read".toList.map Char.toNat, []⟩ := by
  apply checks_of_observe
  decide +kernel
