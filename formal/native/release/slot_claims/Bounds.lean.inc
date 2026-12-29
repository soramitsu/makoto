namespace SlotScalar@0@
@4@
@5@
theorem checked @1@ (h : domain @2@ = true) :
    covered @2@ = true ∧ (events @2@).all (inside @3@) = true := by
  unfold domain at h
  unfold covered events
  simp only [inside,W,List.all_cons,List.all_nil,BitVec.sub_eq_add_neg] at *
  bv_decide (config := {binaryProofs := false, trimProofs := false, timeout := 300})
end SlotScalar@0@