namespace @0@
def valid @1@ : Bool :=
@3@  @4@
def evaluated @1@ : List (Nat × Bool) :=
@3@  @5@
def fixed : List (Nat × Bool) := @6@
theorem guards @1@ (admitted : valid @2@ = true) : evaluated @2@ = fixed := by
  unfold evaluated fixed valid at *
  simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true] at *
  bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 300})
end @0@
