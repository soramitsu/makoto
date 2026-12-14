-- Follow the empty table through construction and the copied key through
-- lookup. The table contracts refer to its own view and the owned string.
namespace NativeProof.StoreRead
open MakotoPkg MakotoPkg.m_kvstore Makoto.V2

theorem newTableValid : @kvstore::new#s3.refinement.1@ := by
  intro _ _ _ _ _ fresh moved _ _ store _
  rw [store, moved]
  exact fresh.1

run_cmd do
  checkNativeProofAxioms ``newTableValid

theorem newView : @kvstore::new#s4.assert.1@ := by
  intro _ _ _ _ _ _ fresh moved _ _ store _ bind _
  rw [bind, store, moved]
  exact fresh.2

run_cmd do
  checkNativeProofAxioms ``newView

theorem newHistory : @kvstore::new#s5.assert.1@ := by
  intro _ _ _ _ _ _ _ _ empty _ store _ bind _ _
  rw [bind, store, empty]

run_cmd do
  checkNativeProofAxioms ``newHistory

theorem newReplay : @kvstore::new#s7.assert.1@ := by
  intros
  rfl

run_cmd do
  checkNativeProofAxioms ``newReplay

theorem newOrigin : @kvstore::new#s8.assert.1@ := by
  iterate 14 intro
  intro view history zero replay
  rw [replay, view, history]
  exact zero

run_cmd do
  checkNativeProofAxioms ``newOrigin

theorem newEmpty : @kvstore::new#s9.postcondition.1@ := by
  iterate 14 intro
  intro view _ _ _ origin
  exact ⟨view, origin⟩

run_cmd do
  checkNativeProofAxioms ``newEmpty

theorem newNoUndo : @kvstore::new#s9.postcondition.2@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``newNoUndo

theorem newValid : @kvstore::new#s9.refinement.1@ := by
  iterate 13 intro
  intro store _ _ _ _ _
  exact store.2

run_cmd do
  checkNativeProofAxioms ``newValid

theorem getUtf8 : @kvstore::get#s0.precondition.1@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``getUtf8

-- The failure to copy the key returns the allocation error directly.
theorem getKeyFailure : @kvstore::get#s4.postcondition.1@ := by
  iterate 18 intro
  intro result _
  rw [result]
  exact ⟨fun ok => (by decide : (1 : Int) ≠ 0) ok |>.elim,
    fun _ => ⟨fun _ => trivial, fun bad => bad rfl⟩⟩

run_cmd do
  checkNativeProofAxioms ``getKeyFailure

theorem getValid : @kvstore::get#s6.precondition.1@ := by
  intros
  assumption

run_cmd do
  checkNativeProofAxioms ``getValid

-- On successful conversion the new key has exactly the input bytes. This
-- transports both the hit and the miss in the table's lookup contract.
theorem getLookup : @kvstore::get#s8.postcondition.1@ := by
  intro _ key _ _ _ _ k _ _
  intro _ _ _ _ _ convert read tmp _ ok value _ bind _ _ lookup result
  have bytes : m_string.sf_bytes k = key := by
    rw [bind, value ok]
    rw [tmp, read] at ok ⊢
    exact (convert.1 ok).1
  rw [result, ← bytes]
  exact lookup

run_cmd do
  checkNativeProofAxioms ``getLookup

end NativeProof.StoreRead

-- Reservation may change capacity but preserves every prior byte. The
-- successful branch must establish room before applying the push contract.
namespace NativeProof.StoreByte

theorem failedNotOk : @kvstore::push_byte#s6.postcondition.1@ := by
  iterate 22 intro
  intro result ok
  rw [result] at ok
  exact ((by decide : (1 : Int) ≠ 0) ok).elim

run_cmd do
  checkNativeProofAxioms ``failedNotOk

theorem failedUnchanged : @kvstore::push_byte#s6.postcondition.2@ := by
  iterate 13 intro
  intro same _ _ write
  intros
  rw [write, same]

run_cmd do
  checkNativeProofAxioms ``failedUnchanged

theorem roomForByte : @kvstore::push_byte#s7.precondition.1@ := by
  intro _ _ reserved _ _ _ _ _
  intro _ _ _ same room _ write read bind test branch
  rw [test, bind, read] at branch
  have ok : reserved = true := by simpa using branch
  rw [write, same]
  exact room ok

run_cmd do
  checkNativeProofAxioms ``roomForByte

theorem appendedByte : @kvstore::push_byte#s9.postcondition.1@ := by
  iterate 14 intro
  intro same _ _ afterReserve _ _ _ _ _ pushed _ afterPush _ _
  rw [afterPush, pushed, afterReserve, same]

run_cmd do
  checkNativeProofAxioms ``appendedByte

theorem pushedNotErr : @kvstore::push_byte#s9.postcondition.2@ := by
  iterate 26 intro
  intro result failed
  rw [result] at failed
  exact ((by decide : (0 : Int) ≠ 1) failed).elim

run_cmd do
  checkNativeProofAxioms ``pushedNotErr

end NativeProof.StoreByte
