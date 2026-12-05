/- A decoded BL consumes its own instruction and the complete cost of the
   compressor. Its caller may observe arbitrary data and flags at resumption.
   Returning Darwin calls count only their caller instruction. -/
inductive Finishes (decodeAt : Nat → Option Transfer) (dest cost : Nat)
    (body : Array Norito.Native.FixedRounds.Op) : Nat → Nat → Prop where
  | ret {pc} (op : decodeAt pc = some .ret) : Finishes decodeAt dest cost body pc 1
  | stop {pc} (op : decodeAt pc = some .abort) : Finishes decodeAt dest cost body pc 1
  | go {pc t budget tail} (op : decodeAt pc = some (.go t))
      (done_ : Finishes decodeAt dest cost body t tail) (fits : 1+tail ≤ budget) :
      Finishes decodeAt dest cost body pc budget
  | choose {pc a b budget left right} (op : decodeAt pc = some (.choose a b))
      (l : Finishes decodeAt dest cost body a left) (lf : 1+left ≤ budget)
      (r : Finishes decodeAt dest cost body b right) (rf : 1+right ≤ budget) :
      Finishes decodeAt dest cost body pc budget
  | call {pc resume budget tail} (op : decodeAt pc = some (.call dest resume))
      (returns : ∀ (input : Norito.Native.FixedRounds.Concrete) oracle,
        Norito.Native.FixedRounds.returns body oracle cost 0 input = true)
      (cont : Finishes decodeAt dest cost body resume tail) (fits : 1+cost+tail ≤ budget) :
      Finishes decodeAt dest cost body pc budget
