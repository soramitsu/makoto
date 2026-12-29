
theorem indexedGuard (top : Int) (cursor : BitVec 64) :
    ∃ block width slot,
      indexedBlock (atPC @0@) (atPC @1@) (atPC @2@) (depth @2@) =
        some (block,width) ∧ spill (atPC @3@) (atPC @4@) (@5@) = some slot ∧
      ∀ before after, StoreWrites before after (top+block+((cursor &&& BitVec.ofNat 64 (width-1)).toNat : Int)) 1 →
        SameGuard before after (top+slot) := by
  refine ⟨@6@,@7@,@8@,by decide +kernel,by decide +kernel,?_⟩
  intro before after eff
  have hm : (cursor &&& BitVec.ofNat 64 (@7@-1)).toNat = cursor.toNat % @7@ := by
    change (cursor &&& BitVec.ofNat 64 (2^@9@-1)).toNat = cursor.toNat % 2^@9@
    rw [BitVec.toNat_and]
    simpa using Nat.and_two_pow_sub_one_eq_mod cursor.toNat @9@
  rw [hm] at eff
  exact indexed_preserves (by decide +kernel) (by decide +kernel) top cursor before after eff
