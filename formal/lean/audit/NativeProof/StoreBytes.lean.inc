-- Equality of byte sequences needs the index bounds on both sides.
namespace NativeProof.StoreBytes

theorem leftIndex : @kvstore::same_bytes#d.spec_wf.1@ := by
  intro _ _ _ _ _ _ index
  exact index

run_cmd do
  checkNativeProofAxioms ``leftIndex

theorem rightIndex : @kvstore::same_bytes#d.spec_wf.2@ := by
  intro _ _ _ _ _ length index
  rw [← length]
  exact index

run_cmd do
  checkNativeProofAxioms ``rightIndex

theorem sameBytes : @kvstore::same_bytes#d.lemma.1@ := by
  intro _ _ _ _ length eq
  exact Makoto.Seq.ext length fun i lo hi => eq i ⟨lo, hi⟩

run_cmd do
  checkNativeProofAxioms ``sameBytes

-- The projection of a failed result would index an empty sequence. Each
-- occurrence is guarded by success, so the two tags cannot coincide.
theorem valueProjection : @kvstore::copied_value#d.spec_wf.1@ := by
  intro _ _ _ _ _ _ _ _ ok err
  exact ((by decide : (0 : Int) ≠ 1) (ok.symm.trans err)).elim

run_cmd do
  checkNativeProofAxioms ``valueProjection

theorem valueResult : @kvstore::copied_value#s0.assert.1@ := by
  intro _ _ read prev _ _ _ _ converted _
  obtain ⟨ok, payload⟩ := converted
  rw [if_pos ok] at payload
  cases read with
  | v_Ok v =>
    change v = prev at payload
    rw [payload]
  | v_Err _ => exact ((by decide : (1 : Int) ≠ 0) ok).elim

run_cmd do
  checkNativeProofAxioms ``valueResult

theorem copiedValue : @kvstore::copied_value#d.lemma.1@ := by
  intro _ _ _ prev _ _ _ _ _ lookup result
  rw [result] at lookup
  cases prev <;> exact lookup.1 rfl

run_cmd do
  checkNativeProofAxioms ``copiedValue

theorem lookupProjection : @kvstore::copied_lookup#d.spec_wf.1@ := by
  intro _ _ _ _ _ _ _ ok err
  exact ((by decide : (0 : Int) ≠ 1) (ok.symm.trans err)).elim

run_cmd do
  checkNativeProofAxioms ``lookupProjection

theorem argumentProjection : @kvstore::copied_lookup#s1.spec_wf.1@ := by
  exact lookupProjection

run_cmd do
  checkNativeProofAxioms ``argumentProjection

theorem lookupPayload : @kvstore::copied_lookup#s1.precondition.1@ := by
  intro _ _ _ _ _ _ _ ok
  exact ⟨ok, rfl⟩

run_cmd do
  checkNativeProofAxioms ``lookupPayload

theorem lookupContract : @kvstore::copied_lookup#s1.precondition.2@ := by
  intro _ _ _ _ _ _ lookup _
  exact lookup

run_cmd do
  checkNativeProofAxioms ``lookupContract

theorem copiedLookup : @kvstore::copied_lookup#d.lemma.1@ := by
  intro _ _ _ _ _ _ _ _ value
  exact value

run_cmd do
  checkNativeProofAxioms ``copiedLookup

end NativeProof.StoreBytes
