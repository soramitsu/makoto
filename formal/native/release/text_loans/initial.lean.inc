
open Norito.Native.TextObject
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
def fixtureStores : List (Nat × Nat) :=
  ((List.range @0@).flatMap fun k => [@1@]) ++ [@2@]
theorem fixtureCover : covering 0 fixtureStores = some 65535 := by decide +kernel
theorem fixtureInitialized (m : Memory) (s : Nat) :
  stores m s fixtureStores = zeroRange m s 65535 := by
  simpa using stores_cover m s 0 65535 fixtureStores fixtureCover
theorem fixtureFrame (sp : Nat) :
  sp+@3@+65535 ≤ sp+@4@ ∧ sp+@4@+65535 ≤ sp+@5@ ∧
  sp+@5@+8 ≤ sp+@6@ ∧ (sp+@6@+48) - sp = @7@ := by omega
