-- Follow each public write path through the emitted return and join equations.
namespace NativeProof.StoreOrigin
open MakotoPkg MakotoPkg.m_collections Makoto.V2
noncomputable section

-- The search result selects exactly one receiver and one return value.
-- Both replacement and growth must preserve validity and update the view.
theorem insertValid : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s29.postcondition.1@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ branches _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ replaced _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ pushed _ _ _ _ _ _ _ hit miss _
    _
  rcases branches with y | n
  · rw [hit y]
    exact replaced y
  · rw [miss n]
    exact pushed n

theorem insertView : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s29.postcondition.2@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ branches _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ replaced
    _ _ okHit _ packHit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ pushed _ _ okMiss _ packMiss _ hit miss retHit
    retMiss
  rcases branches with y | n
  · rw [hit y, retHit y, packHit y, okHit y]
    exact ⟨fun _ => replaced y, fun bad => (bad rfl).elim⟩
  · rw [miss n, retMiss n, packMiss n, okMiss n]
    exact ⟨fun _ => pushed n, fun bad => (bad rfl).elim⟩

-- The previous value returned on replacement is the entry found before the write.
theorem insertPrior : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s29.postcondition.3@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ branches _ _ present bucket
    _ _ _ _ read _ _ _ _ _ _ _ _ _ _ moved previous _ _ _
    someOld _ okHit _ packHit _ absent _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ noOld _ okMiss _ packMiss _ _ _ retHit
    retMiss
  rcases branches with y | n
  · rw [retHit y, packHit y, okHit y, someOld y, previous y, moved y, read y, bucket y]
    exact ⟨fun _ => present y, fun bad => (bad rfl).elim⟩
  · rw [retMiss n, packMiss n, okMiss n, noOld n]
    exact ⟨fun _ => absent n, fun bad => (bad rfl).elim⟩

-- Reservation failure keeps the original entries, even if capacity changes.
theorem failedValid : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s24.postcondition.1@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ valid
    _ _ _ _
  exact valid

theorem failedView : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s24.postcondition.2@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    same _ err _
  rw [err]
  exact ⟨fun impossible => ((by decide : (1 : Int) ≠ 0) impossible).elim,
    fun _ => ⟨fun _ => same, fun bad => bad rfl⟩⟩

theorem failedPrior : @collections::collections::HashMap<string::String,Vec<u8>>::try_insert#s24.postcondition.3@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ err _
  rw [err]
  exact ⟨fun impossible => ((by decide : (1 : Int) ≠ 0) impossible).elim,
    fun _ => ⟨fun _ => trivial, fun bad => bad rfl⟩⟩

-- Deletion only changes a chain on a hit. The returned bytes precede the move.
theorem removeView : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s20.postcondition.1@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ valid _ _ _ _ _ _ _ _ _ _ _ branches _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ afterValid deleted _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ unchanged _ _ hit miss _ _
  rcases branches with y | n
  · rw [hit y]
    exact ⟨afterValid y, deleted y⟩
  · rw [miss n]
    exact ⟨valid, (unchanged n).symm⟩

theorem removePrior : @collections::collections::HashMap<string::String,Vec<u8>>::remove#s20.postcondition.2@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ result
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ branches _ _ present bucket _
    _ _ _ read _ _ _ moved entry _ _ _ _ _ _ _ _ _ _ _
    previous _ _ saved oldValue _ someOld _ pack _ absent _ noOld _ _ _ retHit retMiss
  rcases branches with y | n
  · have last := ((retHit y).trans (pack y)).trans (someOld y)
    subst last
    dsimp only
    rw [oldValue y, saved y, previous y, entry y, moved y, read y, bucket y]
    exact present y
  · have last := (retMiss n).trans (noOld n)
    subst last
    exact absent n

run_cmd do
  checkNativeProofAxioms ``insertValid
  checkNativeProofAxioms ``insertView
  checkNativeProofAxioms ``insertPrior
  checkNativeProofAxioms ``failedValid
  checkNativeProofAxioms ``failedView
  checkNativeProofAxioms ``failedPrior
  checkNativeProofAxioms ``removeView
  checkNativeProofAxioms ``removePrior

end
end NativeProof.StoreOrigin
