import TextObject
open Norito.Native.TextObject
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
def intervals : List (Nat × Nat) :=
  ((List.range @0@).flatMap fun i => @1@
theorem total : covering 0 intervals = some 65535 := by decide +kernel
theorem initialized (m : Memory) (s : Nat) :
    stores m s intervals = zeroRange m s 65535 := by
  simpa using stores_cover m s 0 65535 intervals total
theorem returned (m : Memory) (s d : Nat) :
    zeroRange (Makoto.NativeLoops.Suffix.move (stores m s intervals) s d 65535) (d+65535) 9 =
      zeroRange (stores m s intervals) d 65544 := by
  rw [initialized, constructor]
theorem assigned (m : Memory) (s d n : Nat) (valid : Bool) (sep : s+n ≤ d ∨ d+n ≤ s) :
    nativeAssign @2@ m s d n valid = sourceAssign m s d n valid :=
  assignment m s d n valid sep
