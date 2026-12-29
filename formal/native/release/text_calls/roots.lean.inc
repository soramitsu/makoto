def @0@Prefix : List Nat := @1@
theorem @0@EntryRoots (first last size : Nat)
@2@    : @3@ @4@ @0@Prefix first last size = some @5@ ∨ @3@ @4@ @0@Prefix first last size = some @6@ := by
  by_cases under : last < first <;> by_cases over : size < last <;> by_cases empty : last-first = 0
  all_goals first | omega | simp [@3@, @0@Prefix, condTarget, bits, target, signed, guard, under, over, empty]
