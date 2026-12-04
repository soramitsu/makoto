import Makoto.NativeLoops
import Lean

/-! Unsigned arithmetic in `mk_parallel_chunk` in
`crates/makoto-cgen/src/parallel.c`. The emitted C uses a 64-bit `size_t`.
A valid dispatch index is less than the chosen chunk count, so the divisor is
positive. The final theorem also checks the unsigned byte-distance comparison
that admits an aligned input to the map kernel. It assumes the supplied
addresses refer to valid input and output ranges. -/

namespace Makoto.NativeLoops

/-- The worker's multiplication, offset, length and exclusive end are bounded by
the original element count. The incremented quotient is needed only when this
worker gets one of the remainder elements. -/
theorem chunk_arithmetic_bounds {count chunks chunk : Nat} (valid : chunk < chunks) :
    let quotient := count / chunks
    let remainder := count % chunks
    let product := chunk * quotient
    let offset := first count chunks chunk
    let length := quotient + (if chunk < remainder then 1 else 0)
    product ≤ offset ∧ offset ≤ count ∧ length ≤ count ∧ offset + length ≤ count ∧
      (chunk < remainder → quotient + 1 ≤ count) := by
  dsimp
  have productOrder : (chunk + 1) * (count / chunks) ≤ chunks * (count / chunks) :=
    Nat.mul_le_mul_right (count / chunks) (by omega)
  have prefixOrder : min (chunk + 1) (count % chunks) ≤ min chunks (count % chunks) := by
    omega
  have stop : first count chunks (chunk + 1) ≤ count := calc
    first count chunks (chunk + 1) ≤ first count chunks chunks :=
      Nat.add_le_add productOrder prefixOrder
    _ = count := (covers count chunks (by omega)).2
  rw [adjacent] at stop
  refine ⟨Nat.le_add_right _ _, Nat.le_trans (Nat.le_add_right _ _) stop,
    Nat.le_trans (Nat.le_add_left _ _) stop, stop, ?_⟩
  intro extra
  rw [if_pos extra] at stop
  exact Nat.le_trans (Nat.le_add_left _ _) stop

/-- The word operations in the C worker. The conditional addend for the start
offset is the smaller of the chunk index and the remainder. -/
def chunkWords {width : Nat} (count chunks chunk : BitVec width) :
    BitVec width × BitVec width :=
  let quotient := count / chunks
  let remainder := count % chunks
  (chunk * quotient + (if chunk < remainder then chunk else remainder),
   quotient + (if chunk < remainder then 1 else 0))

/-- The unsigned word operations agree exactly with the natural schedule.
The derived exclusive end also fits in a word, including when it equals the
original count at the largest representable value. -/
theorem chunk_words_exact {width : Nat} (count chunks chunk : BitVec width)
    (valid : chunk < chunks) :
    let quotient := count.toNat / chunks.toNat
    let remainder := count.toNat % chunks.toNat
    let (offset, length) := chunkWords count chunks chunk
    (chunk * (count / chunks)).toNat = chunk.toNat * quotient ∧
      offset.toNat = first count.toNat chunks.toNat chunk.toNat ∧
      length.toNat = quotient + (if chunk.toNat < remainder then 1 else 0) ∧
      (offset + length).toNat = offset.toNat + length.toNat ∧
      offset.toNat + length.toNat ≤ count.toNat ∧ count.toNat ≤ 2 ^ width - 1 ∧
      (chunk.toNat < remainder → quotient + 1 < 2 ^ width) := by
  have validNat := BitVec.lt_def.mp valid
  obtain ⟨productBound, offsetBound, lengthBound, endBound, extraBound⟩ :=
    chunk_arithmetic_bounds (count := count.toNat) validNat
  have oneFits : 1 < 2 ^ width := by
    have := chunks.isLt
    omega
  let quotient := count / chunks
  let remainder := count % chunks
  let product := chunk * quotient
  let extraOffset := if chunk < remainder then chunk else remainder
  let bonus : BitVec width := if chunk < remainder then 1 else 0
  have quotientNat : quotient.toNat = count.toNat / chunks.toNat := BitVec.toNat_udiv
  have remainderNat : remainder.toNat = count.toNat % chunks.toNat := BitVec.toNat_umod
  have extraIff : chunk < remainder ↔ chunk.toNat < count.toNat % chunks.toNat := by
    rw [BitVec.lt_def, remainderNat]
  have extraOffsetNat : extraOffset.toNat = min chunk.toNat (count.toNat % chunks.toNat) := by
    by_cases extra : chunk < remainder
    · simp only [extraOffset, if_pos extra, Nat.min_eq_left (Nat.le_of_lt (extraIff.mp extra))]
    · have order := Nat.le_of_not_lt (mt extraIff.mpr extra)
      simp only [extraOffset, if_neg extra, remainderNat, Nat.min_eq_right order]
  have bonusNat : bonus.toNat = (if chunk.toNat < count.toNat % chunks.toNat then 1 else 0) := by
    by_cases extra : chunk < remainder
    · simp only [bonus, if_pos extra, if_pos (extraIff.mp extra),
        BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt oneFits]
    · simp only [bonus, if_neg extra, if_neg (mt extraIff.mpr extra)]
      rfl
  have productFits : chunk.toNat * quotient.toNat < 2 ^ width := by
    rw [quotientNat]
    exact Nat.lt_of_le_of_lt (Nat.le_trans productBound offsetBound) count.isLt
  have productNat : product.toNat = chunk.toNat * (count.toNat / chunks.toNat) := by
    change (chunk * quotient).toNat = _
    rw [BitVec.toNat_mul_of_lt productFits, quotientNat]
  have offsetFits : product.toNat + extraOffset.toNat < 2 ^ width := by
    rw [productNat, extraOffsetNat]
    exact Nat.lt_of_le_of_lt offsetBound count.isLt
  have offsetNat : (product + extraOffset).toNat = first count.toNat chunks.toNat chunk.toNat := by
    rw [BitVec.toNat_add_of_lt offsetFits, productNat, extraOffsetNat, first]
  have lengthFits : quotient.toNat + bonus.toNat < 2 ^ width := by
    rw [quotientNat, bonusNat]
    exact Nat.lt_of_le_of_lt lengthBound count.isLt
  have lengthNat : (quotient + bonus).toNat =
      count.toNat / chunks.toNat + (if chunk.toNat < count.toNat % chunks.toNat then 1 else 0) := by
    rw [BitVec.toNat_add_of_lt lengthFits, quotientNat, bonusNat]
  have sumBound : (product + extraOffset).toNat + (quotient + bonus).toNat ≤ count.toNat := by
    rwa [offsetNat, lengthNat]
  exact ⟨productNat, offsetNat, lengthNat,
    BitVec.toNat_add_of_lt (Nat.lt_of_le_of_lt sumBound count.isLt), sumBound,
    by have := count.isLt; omega, fun extra => Nat.lt_of_le_of_lt (extraBound extra) count.isLt⟩

/-- On the flat-address target, passing the unsigned range guard for every source
implies the elementwise independence condition used by the scheduling proof.
Equal addresses support in-place maps. The other branch subtracts the lesser
address from the greater and compares that distance with the exact byte count. -/
theorem MultiMap.of_machine_byte_guard {width arity dst : Nat} {src : Fin arity → Nat}
    (count bytes destination : BitVec width) (source : Fin arity → BitVec width)
    (positive : 0 < bytes.toNat) (sizeGuard : count ≤ BitVec.allOnes width / bytes)
    (destAddress : destination.toNat = dst * bytes.toNat)
    (srcAddress : ∀ k, (source k).toNat = src k * bytes.toNat)
    (guard : ∀ k, destination = source k ∨
      count * bytes ≤ (if destination > source k then destination - source k else source k - destination)) :
    Independent dst src count.toNat := by
  have productBound : count.toNat * bytes.toNat ≤ (BitVec.allOnes width).toNat := by
    apply (Nat.le_div_iff_mul_le positive).mp
    simpa only [BitVec.toNat_udiv] using BitVec.le_def.mp sizeGuard
  have productExact := BitVec.toNat_mul_of_lt (Nat.lt_of_le_of_lt productBound (BitVec.allOnes width).isLt)
  apply of_byte_guard positive
  intro k
  dsimp only
  rw [← destAddress, ← srcAddress k]
  rcases guard k with same | apart
  · exact Or.inl (congrArg BitVec.toNat same)
  right
  by_cases direction : destination > source k
  · rw [if_pos direction] at apart
    rw [if_pos (BitVec.lt_def.mp direction)]
    have ordered := BitVec.le_def.mpr (Nat.le_of_lt (BitVec.lt_def.mp direction))
    simpa only [productExact, BitVec.toNat_sub_of_le ordered] using BitVec.le_def.mp apart
  · rw [if_neg direction] at apart
    have order := mt BitVec.lt_def.mpr direction
    rw [if_neg order]
    have ordered := BitVec.le_def.mpr (Nat.le_of_not_lt order)
    simpa only [productExact, BitVec.toNat_sub_of_le ordered] using BitVec.le_def.mp apart

open Lean in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for theoremName in #[``chunk_arithmetic_bounds, ``chunk_words_exact, ``MultiMap.of_machine_byte_guard] do
    for axiomName in ← collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "{theoremName} uses unadmitted assumption {axiomName}"

end Makoto.NativeLoops
