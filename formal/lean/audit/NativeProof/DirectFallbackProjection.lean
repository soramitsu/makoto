import audit.NativeProof.DirectClosureReceipt
import audit.NativeProof.StorageColumns

namespace NativeProof.DirectFallbackProjection
open DirectClosureReceipt StorageColumns TranslateRoots

private theorem zero_tail {cols : List Nat} (pos : ∀ j ∈ cols, j ≠ 0) :
    cols.map sentinel = List.replicate cols.length (0 : Int) := by
  induction cols with
  | nil => rfl
  | cons j js ih =>
    have hj := pos j (by simp)
    have rest := ih (fun k hk => pos k (by simp [hk]))
    simp only [List.map_cons, List.length_cons, List.replicate_succ, rest]
    simp [sentinel, hj]

/-- At any encounter count, including zero, declaration-order projection of an
empty expansion gives exactly the matrix used in the direct receipt theorem. -/
theorem finish_empty (slots : Entries) (layout : dense slots) :
    finish (columns slots) [] =
      [[Prefix.rowOf (((matrix slots.length).head!).map BitVec.toInt)]] := by
  have perm := emitted_order slots layout
  have pos (j) (mem : j ∈ columns slots) : j ≠ 0 := by
    have h := List.mem_range'_1.mp (perm.mem_iff.mp mem)
    omega
  have count := perm.length_eq
  simp only [List.length_range'] at count
  change [[Prefix.rowOf (sentinel 0 :: (columns slots).map sentinel)]] =
    [[Prefix.rowOf (((-1 : BitVec 128) :: List.replicate slots.length 0).map BitVec.toInt)]]
  rw [zero_tail pos, count]
  simp [sentinel, List.map_replicate]

end NativeProof.DirectFallbackProjection
