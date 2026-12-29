∀ (layout : Fin 3) (failed marked : Bool) (heap : (Nat → BitVec 8)) (pos : BitVec 64) (callee : (Bool → (Nat → BitVec 8) → BitVec 64 → Bool × BitVec 64 × (Nat → BitVec 8))),
  @NATIVE@
  @SOURCE@
  actual = expected
