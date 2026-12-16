import CaptureEncoding

/-!
Direct projection consumes a typed receipt at a time. It never needs
an encoding of an absent payload or of the six padding bytes. Compare
its vectors with the measured reader, including every intermediate
slice, before considering the effect of preallocated storage.
-/
namespace NiuePay.A64.Deferred.Capture.Projection
open NiuePay.Batch ColumnMemory
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def direct (rs : List Receipt) : Vectors :=
  rs.foldl (fun vs r => append stores vs (project r)) empty

theorem directRows (rs : List Receipt) :
    direct rs = (rs.map project).foldl (append stores) empty := by
  rw [List.foldl_map]
  rfl

private theorem packedFold (rows : List Row) {prior : List Row} {vs : Vectors}
    (ok : Represents vs prior) :
    Represents (rows.foldl (append stores) vs) (prior ++ rows) := by
  induction rows generalizing prior vs with
  | nil => simpa using ok
  | cons r rest ih => simpa using ih (advanced ok r)

theorem directPacked (rs : List Receipt) : Represents (direct rs) (rs.map project) := by
  rw [directRows]
  simpa using packedFold (rs.map project) initial

variable {m : Memory} {p : Word} {rs : List Receipt}

/-- The measured countdown has the same result as the fold, even
starting in the middle of the input with nonempty vectors. -/
theorem driveFold (src : Source m p rs) (vs : Vectors) :
    drive stores m rs.length (p+64) (BitVec.ofNat 64 (rs.length*160)) vs =
      some ((rs.map project).foldl (append stores) vs) := by
  induction rs generalizing p vs with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨read, later⟩ := consumed src
    have room := src.fits
    rw [List.length_cons, Nat.succ_mul] at room
    have nz : BitVec.ofNat 64 (rest.length*160 + 160) ≠ (0 : Word) := by
      rw [Ne, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change ¬_ = 0
      omega
    have cursor : p + 64 + 160 = p + 160 + 64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [List.length_cons, Nat.succ_mul, drive, if_neg nz, BitVec.add_sub_cancel, read]
    simp only [Option.bind_eq_bind, Option.bind_some, cursor, BitVec.ofNat_add]
    rw [show BitVec.ofNat 64 (rest.length*160) + BitVec.ofNat 64 160 - 160 =
      BitVec.ofNat 64 (rest.length*160) from BitVec.add_sub_cancel _ (160 : Word)]
    exact ih later (append stores vs (project r))

theorem constructed (src : Source m p rs) :
    construct stores m p (BitVec.ofNat 64 rs.length) = some (direct rs) := by
  have room := src.fits
  rw [construct, countdown, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), directRows]
  exact driveFold src empty

theorem encoded (old : Memory) (fill : Encoding.Fill) (fit : p.toNat + rs.length*160 < 2^64)
    (aligned : p.toNat % 8 = 0) :
    construct stores (Encoding.write old p rs fill) p (BitVec.ofNat 64 rs.length) =
      some (direct rs) :=
  constructed (Encoding.source old fill fit aligned)

/-- Two arrays may differ in padding, inactive payloads and even
the active values whose projections are the same. -/
theorem equivalent {m' : Memory} {p' : Word} {rs' : List Receipt}
    (left : Source m p rs) (right : Source m' p' rs')
    (same : rs.map project = rs'.map project) :
    construct stores m p (BitVec.ofNat 64 rs.length) = some (direct rs) ∧
    construct stores m' p' (BitVec.ofNat 64 rs'.length) = some (direct rs) := by
  refine ⟨constructed left, ?_⟩
  rw [constructed right, directRows, directRows, same]

/-- The start may equal the end and the requested length may extend
past the end. The last slice always truncates to the available rows. -/
theorem window (src : Source m p rs) {start : Nat} (inside : start ≤ rs.length) (n : Nat) :
    Source m (offset p (start*160)) ((rs.drop start).take n) := by
  have room := src.fits
  have base : (offset p (start*160)).toNat = p.toNat + start*160 := position (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [base, List.length_take, List.length_drop]
    omega
  · have align := src.aligned
    omega
  · intro k r found
    rw [List.getElem?_take] at found
    split at found
    · rw [List.getElem?_drop] at found
      have addr : offset (offset p (start*160)) (k*160) = offset p ((start+k)*160) := by
        rw [offset, offset, offset, Nat.add_mul, BitVec.ofNat_add, BitVec.add_assoc]
      rw [addr]
      exact src.fields (start+k) r found
    · contradiction

/-- One byte in an arbitrary slice of the original eight columns.
Both positions use the column's own stride. -/
theorem sliceByte (rs : List Receipt) (start n k : Nat)
    (hk : k < ((rs.drop start).take n).length) (c : Nat) (hc : c < 8)
    (i : Nat) (hi : i < stride (wide c)) :
    (direct ((rs.drop start).take n) c).bytes (k * stride (wide c) + i) =
      (direct rs c).bytes ((start+k) * stride (wide c) + i) := by
  rw [List.length_take, List.length_drop] at hk
  have found := List.getElem?_eq_getElem (l := rs.map project) (i := start+k)
    (by rw [List.length_map]; omega)
  rw [(directPacked rs c hc).bytes _ _ found i hi]
  refine (directPacked _ c hc).bytes k _ ?_ i hi
  rw [List.map_take, List.map_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  exact found

#print axioms directRows
#print axioms directPacked
#print axioms driveFold
#print axioms constructed
#print axioms encoded
#print axioms equivalent
#print axioms window
#print axioms sliceByte
end NiuePay.A64.Deferred.Capture.Projection
