
def raw : Array Nat := #$code$
def rows : Array Row := #[$rows$]
def block (start size : Nat) := (List.range' start size).all (localCheck raw rows)

theorem join {start a b : Nat} (l : block start a = true) (r : block (start+a) b = true) : block start (a+b) = true := by
  unfold block at *
  rw [← List.range'_append_1, List.all_append,l,r]; rfl

theorem fromBlocks (h : block 0 $size$ = true) : Returns raw rows 0 := by
  apply checkedReturns _ _ _ (by decide +kernel)
  apply admitted
  have size : rows.size = $size$ := by decide +kernel
  simpa only [size,List.range_eq_range'] using h

def altered := raw.set! $pc$ $changed$
private theorem badPC : localCheck altered rows $pc$ = false := by decide +kernel
theorem wrongBackedgeRejected : (List.range rows.size).all (localCheck altered rows) = false := by
  cases eq : (List.range rows.size).all (localCheck altered rows) with
  | false => rfl
  | true => have bad := List.all_eq_true.mp eq $pc$ (List.mem_range.mpr (by decide +kernel)); rw [badPC] at bad; contradiction
theorem selfEdge : Norito.Native.ReleaseCrc.branchTarget $byte$ altered[$pc$]! 5 19 = some $byte$ ∧ altered[$pc$]! &&& 0xff00001f = 0x54000001 := by decide +kernel
theorem spins (k : Nat) : followNE altered $left$ $right$ $byte$ k = some $byte$ :=
  staysAt altered $left$ $right$ $byte$ $changed$ (by decide) (by decide +kernel) (by decide) selfEdge.1 k
end Norito.Release.Crc64Progress
