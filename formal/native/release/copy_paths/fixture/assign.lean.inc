import TextObject
open Norito.Native.TextObject
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
def intervals : List (Nat × Nat) :=
  ((List.range 1023).flatMap fun i => [(i*64+0,16), (i*64+16,16), (i*64+32,16), (i*64+48,16)]) ++ [(65472,16), (65488,16), (65504,16), (65520,8), (65528,4), (65532,2), (65534,1)]
theorem total : covering 0 intervals = some 65535 := by decide +kernel
theorem initialized (m : Memory) (s : Nat) :
    stores m s intervals = zeroRange m s 65535 := by
  simpa using stores_cover m s 0 65535 intervals total
theorem returned (m : Memory) (s d : Nat) :
    zeroRange (Makoto.NativeLoops.Suffix.move (stores m s intervals) s d 65535) (d+65535) 9 =
      zeroRange (stores m s intervals) d 65544 := by
  rw [initialized, constructor]
theorem assigned (m : Memory) (s d n : Nat) (valid : Bool) (sep : s+n ≤ d ∨ d+n ≤ s) :
    nativeAssign 16 65536 m s d n valid = sourceAssign m s d n valid :=
  assignment m s d n valid sep
