-- Follow the two fallible copies, then the insertion or removal selected
-- by the saved value. Both early errors occur before any table write.
namespace NativeProof.StoreRestore
open MakotoPkg MakotoPkg.m_kvstore Makoto.V2

theorem cloneFailureValid : @kvstore::restore_into#s4.postcondition.1@ := by
  intros
  assumption

theorem cloneFailureNotOk : @kvstore::restore_into#s4.postcondition.2@ := by
  iterate 19 intro
  intro result ok
  rw [result] at ok
  exact ((by decide : (1 : Int) ≠ 0) ok).elim

theorem cloneFailureView : @kvstore::restore_into#s4.postcondition.3@ := by
  intros
  rfl

theorem savedValuePresent : @kvstore::restore_into#s8.variant.1@ := by
  iterate 23 intro
  intro tag _ _ present
  rw [tag] at present
  split at present
  · assumption
  · contradiction

theorem copyFailureValid : @kvstore::restore_into#s14.postcondition.1@ := by
  intros
  assumption

theorem copyFailureNotOk : @kvstore::restore_into#s14.postcondition.2@ := by
  iterate 40 intro
  intro result ok
  rw [result] at ok
  exact ((by decide : (1 : Int) ≠ 0) ok).elim

theorem copyFailureView : @kvstore::restore_into#s14.postcondition.3@ := by
  intros
  rfl

theorem insertPrecondition : @kvstore::restore_into#s16.precondition.1@ := by
  intros
  assumption

theorem insertErrorTag : @kvstore::restore_into#s21.variant.1@ := by
  iterate 58 intro
  intro tag _ bounds failed
  rw [← tag]
  omega

theorem removePrecondition : @kvstore::restore_into#s26.precondition.1@ := by
  intros
  assumption

theorem restoredValid : @kvstore::restore_into#s32.postcondition.1@ := by
  iterate 51 intro
  intro branches
  iterate 13 intro
  intro inserted _ _ insertWrite
  iterate 16 intro
  intro removed _ removeWrite
  iterate 5 intro
  intro someMap noneMap _ _
  rcases branches with present | absent
  · rw [someMap present, insertWrite present]
    exact inserted present
  · rw [noneMap absent, removeWrite absent]
    exact (removed absent).1

-- A cloned key has the original bytes. For a present entry recover the
-- exact copied bytes and the successful try_insert contract. For an
-- absent entry use the remove contract on that same key.
theorem restoredView : @kvstore::restore_into#s32.postcondition.2@ := by
  intro _ key prev _ _ _ _ k disc _ _ _ _ copy
  iterate 25 intro
  intro clone kRead kTmp _ kOk kValue _ kStore _ prevTag
  iterate 5 intro
  intro copied vRead vTmp _ vOk vValue _ vStore
  intro _ _ _ _ inserted _ write read stored _ tag _ _ branches
  intro _ _ _ errResult _ errJoin someResult
  intro _ _ removed _ removeWrite
  iterate 5 intro
  intro someMap noneMap someOut _ success
  have keyEq : m_string.sf_bytes k = m_string.sf_bytes key := by
    rw [kStore, kValue kOk]
    rw [kTmp, kRead] at kOk ⊢
    exact (clone.1 kOk).1
  cases prev with
  | none =>
    have absent : disc ≠ 1 := by rw [prevTag]; decide
    rw [noneMap absent, removeWrite absent]
    have step := (removed absent).2
    unfold m_string.sf_0737472696e673a3a537472696e673a3a76696577 at step
    rw [keyEq] at step
    exact step
  | some old =>
    have present : disc = 1 := prevTag
    have valEq : copy.elems = old.elems := by
      have ok := vOk present
      rw [vStore present, vValue present ok]
      rw [vTmp present, vRead present] at ok ⊢
      simpa only [if_pos ok] using copied present ok
    rcases branches present with ok | failed
    · rw [tag present, stored present, read present] at ok
      rw [someMap present, write present]
      have step := (inserted present).1 ok
      unfold m_string.sf_0737472696e673a3a537472696e673a3a76696577 at step
      rw [keyEq, valEq] at step
      exact step
    · rw [someOut present, someResult present, errJoin present failed,
          errResult present failed] at success
      exact ((by decide : (1 : Int) ≠ 0) success).elim

-- Only try_insert can fail at this join. Its failure branch preserves
-- the original table view, even if it changed the table representation.
theorem restoredErrorView : @kvstore::restore_into#s32.postcondition.3@ := by
  iterate 51 intro
  intro saved
  iterate 14 intro
  intro inserted _ write read stored
  iterate 4 intro
  intro branches okResult errorTag _ _ okJoin _ someResult
  iterate 8 intro
  intro noneResult noneJoin someMap _ someOut noneOut failed
  rcases saved with present | absent
  · rcases branches present with ok | err
    · rw [someOut present, someResult present, okJoin present ok,
          okResult present ok] at failed
      exact ((by decide : (0 : Int) ≠ 1) failed).elim
    · have tag := errorTag present err
      rw [stored present, read present] at tag
      rw [someMap present, write present]
      exact ((inserted present).2 (by rw [tag]; decide)).1 tag
  · rw [noneOut absent, noneJoin absent, noneResult absent] at failed
    exact ((by decide : (0 : Int) ≠ 1) failed).elim

run_cmd do
  checkNativeProofAxioms ``cloneFailureValid
  checkNativeProofAxioms ``cloneFailureNotOk
  checkNativeProofAxioms ``cloneFailureView
  checkNativeProofAxioms ``savedValuePresent
  checkNativeProofAxioms ``copyFailureValid
  checkNativeProofAxioms ``copyFailureNotOk
  checkNativeProofAxioms ``copyFailureView
  checkNativeProofAxioms ``insertPrecondition
  checkNativeProofAxioms ``insertErrorTag
  checkNativeProofAxioms ``removePrecondition
  checkNativeProofAxioms ``restoredValid
  checkNativeProofAxioms ``restoredView
  checkNativeProofAxioms ``restoredErrorView

end NativeProof.StoreRestore
