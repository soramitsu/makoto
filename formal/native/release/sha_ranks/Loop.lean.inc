def raw@0@ : List Nat := [@1@]
def decoded@0@ := lift @0@ @2@ @3@ raw@0@
theorem lifted@0@ : decoded@0@ = some @4@ := by decide +kernel
theorem bound@0@ (n : Nat) (z : Bool) @5@ :
    ∀ ops, decoded@0@ = some ops → ExitWithin ops (@6@) ⟨@7@,n,z⟩ := by
  simp only [lifted@0@, Option.some.injEq, forall_eq']
  exact @8@
