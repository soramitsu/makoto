-- Prove the literal layouts and the exact outcomes separately. An
-- admitted Ok result still has to preserve every byte, including zero.
namespace NativeProof.TextExamples
open Makoto.Seq MakotoPkg.m_string NativeProof.TextContracts

private theorem literal (s : List Int) (size : len s ≤ 18446744073709551615)
    (bounds : ∀ n ∈ s, 0 ≤ n ∧ n ≤ 255) :
    len s ≤ len s ∧ len s ≤ 18446744073709551615 ∧ Bytes s := by
  refine ⟨Int.le_refl _, size, ?_⟩
  intro i lo hi
  rw [get_eq_getElem s lo hi]
  exact bounds _ (List.getElem_mem _)

private theorem textSlice (n : Int) (lo : 0 ≤ n) (hi : n < 128) :
    0 ≤ len [n] ∧ len [n] ≤ 18446744073709551615 ∧ Bytes [n] := by
  refine ⟨len_nonneg _, show (1 : Int) ≤ 18446744073709551615 by decide, ?_⟩
  intro i a b
  change i < 1 at b
  rw [show i = 0 by omega, get_cons_zero]
  exact ⟨lo, by omega⟩

private theorem ascii (n : Int) (lo : 0 ≤ n) (hi : n < 128) : sf_utf8 [n] := by
  have bs := (textSlice n lo hi).2.2
  have width : sf_scalar_width [n] 0 = 1 := by
    simp [sf_scalar_width, len, get_cons_zero, hi]
  apply (scanStep [n] 0 bs (by omega) (show (0 : Int) < 1 by decide)).mpr
  rw [width]
  exact ⟨by decide, by decide, Int.le_refl 1, atEnd [n] bs⟩

theorem byteShape : @string::@example1#d.example.1@ := by
  exact ⟨literal [65, 0] (by decide) (by decide), by decide, by decide⟩

run_cmd do
  checkNativeProofAxioms ``byteShape

theorem byteDomain : @string::@example1#d.example.2@ := by
  decide

run_cmd do
  checkNativeProofAxioms ``byteDomain

theorem byteResult : @string::@example1#d.example.3@ := by
  rfl

run_cmd do
  checkNativeProofAxioms ``byteResult

theorem wrongByteShape : @string::@example2#d.example.1@ := by
  exact ⟨byteShape.1, byteShape.2.1, by decide⟩

run_cmd do
  checkNativeProofAxioms ``wrongByteShape

theorem wrongByteDomain : @string::@example2#d.example.2@ := by
  exact byteDomain

run_cmd do
  checkNativeProofAxioms ``wrongByteDomain

theorem wrongByteResult : @string::@example2#d.example.3@ := by
  decide

run_cmd do
  checkNativeProofAxioms ``wrongByteResult

theorem lengthShape : @string::@example3#d.example.1@ := by
  exact ⟨byteShape.1, by decide⟩

run_cmd do
  checkNativeProofAxioms ``lengthShape

theorem lengthResult : @string::@example3#d.example.2@ := by
  rfl

run_cmd do
  checkNativeProofAxioms ``lengthResult

theorem wrongLengthShape : @string::@example4#d.example.1@ := by
  exact ⟨byteShape.1, by decide⟩

run_cmd do
  checkNativeProofAxioms ``wrongLengthShape

theorem wrongLengthResult : @string::@example4#d.example.2@ := by
  decide

run_cmd do
  checkNativeProofAxioms ``wrongLengthResult

theorem emptyShape : @string::@example5#d.example.1@ := by
  exact literal [] (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``emptyShape

theorem emptyResult : @string::@example5#d.example.2@ := by
  exact ⟨rfl, emptyIsValid⟩

run_cmd do
  checkNativeProofAxioms ``emptyResult

theorem zeroShape : @string::@example6#d.example.1@ := by
  exact literal [0] (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``zeroShape

theorem zeroResult : @string::@example6#d.example.2@ := by
  intro bad
  exact (by decide : ([0] : List Int) ≠ []) bad.1

run_cmd do
  checkNativeProofAxioms ``zeroResult

theorem cloneShape : @string::@example7#d.example.1@ := by
  have ok := literal [65] (by decide) (by decide)
  exact ⟨ok, fun _ => ok⟩

run_cmd do
  checkNativeProofAxioms ``cloneShape

theorem cloneResult : @string::@example7#d.example.2@ := by
  exact ⟨fun _ => ⟨rfl, Iff.rfl⟩, fun bad => (bad rfl).elim⟩

run_cmd do
  checkNativeProofAxioms ``cloneResult

theorem emptyCloneShape : @string::@example8#d.example.1@ := by
  exact ⟨cloneShape.1, fun _ => emptyShape⟩

run_cmd do
  checkNativeProofAxioms ``emptyCloneShape

theorem emptyCloneResult : @string::@example8#d.example.2@ := by
  intro bad
  exact (by decide : ([] : List Int) ≠ [65]) (bad.1 rfl).1

run_cmd do
  checkNativeProofAxioms ``emptyCloneResult

theorem fromShape : @string::@example9#d.example.1@ := by
  exact ⟨textSlice 65 (by decide) (by decide), fun _ => cloneShape.1⟩

run_cmd do
  checkNativeProofAxioms ``fromShape

theorem fromDomain : @string::@example9#d.example.2@ := by
  exact ascii 65 (by decide) (by decide)

run_cmd do
  checkNativeProofAxioms ``fromDomain

theorem fromResult : @string::@example9#d.example.3@ := by
  exact ⟨fun _ => ⟨rfl, fromDomain⟩, fun bad => (bad rfl).elim⟩

run_cmd do
  checkNativeProofAxioms ``fromResult

theorem emptyFromShape : @string::@example10#d.example.1@ := by
  exact ⟨fromShape.1, fun _ => emptyShape⟩

run_cmd do
  checkNativeProofAxioms ``emptyFromShape

theorem emptyFromDomain : @string::@example10#d.example.2@ := by
  exact fromDomain

run_cmd do
  checkNativeProofAxioms ``emptyFromDomain

theorem emptyFromResult : @string::@example10#d.example.3@ := by
  intro bad
  exact (by decide : ([] : List Int) ≠ [65]) (bad.1 rfl).1

run_cmd do
  checkNativeProofAxioms ``emptyFromResult

theorem appendShape : @string::@example11#d.example.1@ := by
  exact ⟨cloneShape.1, textSlice 66 (by decide) (by decide),
    literal [65, 66] (by decide) (by decide)⟩

run_cmd do
  checkNativeProofAxioms ``appendShape

theorem appendDomain : @string::@example11#d.example.2@ := by
  exact ⟨fromDomain, ascii 66 (by decide) (by decide)⟩

run_cmd do
  checkNativeProofAxioms ``appendDomain

theorem appendResult : @string::@example11#d.example.3@ := by
  have valid := utf8Concat [65] [66] fromShape.1.2.2 appendShape.2.1.2.2
    appendDomain.1 appendDomain.2
  exact ⟨valid, fun _ => rfl, fun bad => (bad rfl).elim⟩

run_cmd do
  checkNativeProofAxioms ``appendResult

theorem reversedShape : @string::@example12#d.example.1@ := by
  exact ⟨appendShape.1, appendShape.2.1, literal [66, 65] (by decide) (by decide)⟩

run_cmd do
  checkNativeProofAxioms ``reversedShape

theorem reversedDomain : @string::@example12#d.example.2@ := by
  exact appendDomain

run_cmd do
  checkNativeProofAxioms ``reversedDomain

theorem reversedResult : @string::@example12#d.example.3@ := by
  intro bad
  exact (by decide : ([66, 65] : List Int) ≠ [65, 66]) (bad.2.1 rfl)

run_cmd do
  checkNativeProofAxioms ``reversedResult

end NativeProof.TextExamples
