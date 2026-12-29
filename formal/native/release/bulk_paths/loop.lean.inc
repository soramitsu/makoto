namespace L@0@
def tree : Tree := @2@
def rank (s : State) := @3@
theorem checked : tree.valid read @0@ @1@ = true := by decide +kernel
theorem descends : Descent tree @0@ @1@ rank := by
  intro s sel fresh
  by_cases stop : @4@
  all_goals simp [tree,Tree.run,applyInsn,put,rank, *] <;> repeat' first | apply shiftReduces; assumption | apply downReduces; assumption | apply upReduces; assumption | split <;> simp_all
theorem regionBound : Region read @0@ @1@ @5@ := by
  refine ⟨tree,18446744073709551617,rfl,checked,?_,by decide +kernel,?_⟩
  · intro s; apply bounded _ _ _ rank descends 18446744073709551617 s
    simp only [@6@]; first | exact Nat.lt_trans (BitVec.isLt _) (by decide) | split <;> first | decide | exact Nat.lt_trans (BitVec.isLt _) (by decide)
  · exact fun s sel fresh => decodedTrip tree read @0@ @1@ checked sel fresh s
end L@0@
