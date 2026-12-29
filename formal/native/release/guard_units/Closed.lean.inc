def windows@0@ : List Range := [@1@]
theorem safe@0@ : windows@0@.all (fun r => fits @2@ r && misses @3@ r) = true := by decide +kernel
theorem preserves@0@ (sp : Nat) (valid : @2@ ≤ sp) (a b : Mem)
    (writes : Walk sp @2@ windows@0@ a b) : ∀ j, j<8 → b (sp-@3@+j) = a (sp-@3@+j) :=
  walk_intact valid (by decide +kernel) safe@0@ writes
