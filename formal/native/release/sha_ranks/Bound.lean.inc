theorem callWord@0@ : raw@0@[@1@]? = some @2@ ∧
  @2@ >>> 26 = 37 ∧ Norito.Native.Flow.target @3@ (@2@%2^26) 26 = some @4@ := by decide +kernel
theorem complete@0@ (n : Nat) (z : Bool) @5@ (ops : List Op) (dec : decoded@0@ = some ops) :
    Finishes ops @1@ @6@.machine ((@7@)*(@8@+1)) ⟨@9@,n,z⟩ :=
  compose _ @8@ _ _ @6@.allInputs (bound@0@ n z live@10@ ops dec) (Nat.le_refl _)
