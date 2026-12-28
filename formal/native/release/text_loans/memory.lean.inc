open Norito.Native.TextObject Makoto.NativeLoops.Suffix
theorem memcpyBounds (sp : Nat) (valid : sp+131200 < 2^64) :
    sp ≤ sp+64 ∧ sp+64+65535 ≤ sp+65608 ∧ sp+65608+65535 ≤ sp+131200 ∧
    sp+65608+65535 < 2^64 := by omega
theorem memcpyInitialized (m : Memory) (sp i : Nat) (within : i < 65535) :
    (stores m (sp+65608) fixtureStores) (sp+65608+i) = 0 := by
  rw [fixtureInitialized]; unfold zeroRange; rw [if_pos (by omega)]
theorem memcpyCopiesZero (m : Memory) (sp i : Nat) (within : i < 65535) :
    move (stores m (sp+65608) fixtureStores) (sp+65608) (sp+64) 65535 (sp+64+i) = 0 := by
  unfold move; rw [if_pos (by omega)];
  have ix : sp+64+i-(sp+64) = i := by omega
  rw [ix]; exact memcpyInitialized m sp i within
