def effects@0@ : List Range := [@1@]
theorem safe@0@ : effects@0@.all (fun r => fits @2@ r && misses @3@ r) = true := by decide +kernel
theorem preserved@0@ (sp : Nat) (stack : @2@ ≤ sp) (before after : Mem)
    (body : Effects sp @2@ effects@0@ before after) :
    ∀ j, j < 8 → after (sp-@3@+j) = before (sp-@3@+j) :=
  intact sp @2@ @3@ stack (by decide +kernel) body safe@0@
