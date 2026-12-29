
private def raw : Array Nat := #$code$
private def rows : Array Row := #[$rows$]
private theorem checked : (List.range rows.size).all (localCheck raw rows) = true := by decide +kernel
theorem helperReturns : Returns raw rows 0 := by
  exact checkedReturns _ _ _ (by decide +kernel) (admitted checked)
$wrapper$private def altered := raw.set! $pc$ $changed$
theorem wrongBackedgeRejected : (List.range rows.size).all (localCheck altered rows) = false := by decide +kernel
theorem selfEdge : Norito.Native.ReleaseCrc.branchTarget $byte$ altered[$pc$]! 5 19 = some $byte$ ∧ altered[$pc$]! &&& 0xff00001f = 0x54000001 := by decide +kernel
theorem spins (k : Nat) : followNE altered $left$ $right$ $byte$ k = some $byte$ :=
  staysAt altered $left$ $right$ $byte$ $changed$ (by decide) (by decide +kernel) (by decide) selfEdge.1 k
end Norito.Release.Crc64Progress
