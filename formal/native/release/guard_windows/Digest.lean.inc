theorem mask_@0@ : maskWidth @1@ @2@ = some @3@ := by decide +kernel
theorem index_@0@ (cursor : BitVec 64) :
    let dest := (@4@ : Int)+(cursor.toNat%@3@ : Nat)
    (-@5@ : Int) ≤ dest ∧ dest+1 ≤ @6@ ∨ (@6@ : Int)+8 ≤ dest ∧ dest+1 ≤ 0 := by
  have := Nat.mod_lt cursor.toNat (by decide : 0 < @3@); dsimp; omega
def ws_@0@ : List Window := [@7@]
theorem safe_@0@ : ws_@0@.all (safe @5@ @8@ (@6@)) = true := by decide +kernel
theorem kept_@0@ (top result : Int) (old new : Memory)
