import LocalCEntryTable
import LocalCTableInitBytes

/-!
Before the first query, static storage initializes the four owner
records and the generated constructor supplies the table bytes.
Each of the three decoded words is zero in every descriptor.
No existing resident storage or growth assumption is needed.
-/
namespace NativeProof.LocalCEntry
open LocalCFrame (Byte Memory Visible)
open LocalCTableInit (Zero zeroReads zeroReadable)
open LocalCCandidate (Fields metadata)
open LocalCImages (scalar)
open LocalCGuardLog (effect)
open LocalCLookup (Entry Tail)
open LocalCHash (bucket)

variable {v : Visible} {m : Memory} {a b n k i ptr insert : Nat} {bs : List Byte}

theorem zeroPart (zero : Zero m a n) (lo : a ≤ b) (hi : b+k ≤ a+n) : Zero m b k := by
  intro j hj
  have got := zero (b+j-a) (by omega)
  rw [Nat.add_sub_of_le (by omega : a ≤ b+j)] at got
  exact got

theorem zeroScalar (zero : Zero m a 8) : scalar m a 8 = 0 := by
  change LocalCTest.little (effect m a 8).reads = 0
  rw [zeroReads zero]
  rfl

theorem zeroFields (zero : Zero m a 24) : metadata m a = ⟨0,0,0⟩ := by
  unfold metadata
  rw [zeroScalar (a := a) (zeroPart zero (by omega) (by omega)),
      zeroScalar (a := a+8) (zeroPart zero (by omega) (by omega)),
      zeroScalar (a := a+16) (zeroPart zero (by omega) (by omega))]

theorem zeroImage (table : Zero m 64 96) (idx : i < 4) : image m i = ⟨0,0,0⟩ := by
  exact zeroFields (a := cell i) (zeroPart table (by unfold cell; omega) (by unfold cell; omega))

theorem initialized (v : Visible) (table : Zero m 64 96) (owners : Zero m 256 608) :
    All v m := by
  intro i idx
  have t : Zero m (cell i) 24 :=
    zeroPart table (by unfold cell; omega) (by unfold cell; omega)
  have o : Zero m (chain i) 24 :=
    zeroPart owners (by unfold chain; omega) (by unfold chain; omega)
  refine ⟨zeroReadable t, zeroReadable o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [zeroImage table idx, zeroFields o]
  all_goals first | decide | intro j hj; exact (Nat.not_lt_zero j hj).elim

theorem initial (key : Input v m ptr insert bs) (table : Zero m 64 96) (owners : Zero m 256 608) :
    Entry v m x ∧ Tail v m x insert ∧ x.slot m = (bucket bs).val ∧ x.info m = ⟨0,0,0⟩ := by
  have b := initialized v table owners _ (index m)
  exact ⟨key.entry b, key.tail b.limit, key.slot, zeroImage table (index m)⟩

run_cmd do
  checkNativeProofAxioms ``zeroPart
  checkNativeProofAxioms ``zeroScalar
  checkNativeProofAxioms ``zeroFields
  checkNativeProofAxioms ``zeroImage
  checkNativeProofAxioms ``initialized
  checkNativeProofAxioms ``initial

end NativeProof.LocalCEntry
