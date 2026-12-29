
theorem overlapping_indexed_store :
    indexedBlock (atPC @0@) @1@ (atPC @2@) (depth @2@)
      = some (@3@,@4@) ∧
    let cursor : BitVec 64 := @5@
    (@3@ : Int) + ((cursor &&& BitVec.ofNat 64 (@4@-1)).toNat : Int) = @6@ ∧
      ∃ before after, StoreWrites before after (@7@) 1 ∧ ¬SameGuard before after (@7@) := by
  refine ⟨by decide +kernel,by decide +kernel,fun _ => 0,
    fun p => if p = @7@ then 1 else 0,?_,?_⟩
  · intro p outside
    have hp : p ≠ @7@ := by omega
    simp [hp]
  · intro h
    have wrong := h 0 (by decide) (by decide)
    simp at wrong
