-- Inserted after the unmodified declarations by the linked_text observer.
namespace NativeProof.TextContracts
open Makoto.Seq MakotoPkg.m_string
noncomputable section

def Bytes (s : List Int) := ∀ i : Int, 0 ≤ i → i < len s → 0 ≤ get s i ∧ get s i ≤ 255

-- Extra bytes after the source cannot change an already valid scalar.
-- Each continuation must come from the old range, even on the last scalar.
theorem copyWidth (s t : List Int) (i j : Int)
    (hi : 0 ≤ i) (hn : i < len s) (hj : 0 ≤ j) (space : len s - i ≤ len t - j)
    (read : ∀ k : Int, 0 ≤ k → i + k < len s → get t (j+k) = get s (i+k))
    (ok : sf_scalar_width s i ≠ 0) :
    sf_scalar_width t j = sf_scalar_width s i := by
  have first : get t j = get s i := by simpa using read 0 (by omega) (by omega)
  unfold sf_scalar_width at ok ⊢
  rw [if_neg (show ¬(i < 0 ∨ i ≥ len s) by omega)] at ok ⊢
  rw [if_neg (show ¬(j < 0 ∨ j ≥ len t) by omega), first]
  split
  · rfl
  · split
    · rename_i two
      rw [if_neg (by assumption), if_pos two] at ok
      split at ok
      · rename_i good
        rw [read 1 (by omega) (by omega), if_pos ⟨by omega, good.2⟩, if_pos good]
      · contradiction
    · split
      · rename_i three
        rw [if_neg (by assumption), if_neg (by assumption), if_pos three] at ok
        split at ok
        · rename_i good
          rw [read 1 (by omega) (by omega), read 2 (by omega) (by omega)]
          rw [if_pos ⟨⟨⟨⟨by omega, good.1.1.1.2⟩, good.1.1.2⟩, good.1.2⟩, good.2⟩, if_pos good]
        · contradiction
      · split
        · rename_i four
          rw [if_neg (by assumption), if_neg (by assumption), if_neg (by assumption), if_pos four] at ok
          split at ok
          · rename_i good
            rw [read 1 (by omega) (by omega), read 2 (by omega) (by omega), read 3 (by omega) (by omega)]
            rw [if_pos ⟨⟨⟨⟨⟨by omega, good.1.1.1.1.2⟩, good.1.1.1.2⟩, good.1.1.2⟩,
                  good.1.2⟩, good.2⟩, if_pos good]
          · contradiction
        · rfl

theorem scanStep (s : List Int) (i : Int) (bytes : Bytes s) (hi : 0 ≤ i)
    (lt : i < len s) :
    sf_utf8_span s i (len s) ↔
      1 ≤ sf_scalar_width s i ∧ sf_scalar_width s i ≤ 4 ∧ i + sf_scalar_width s i ≤ len s ∧
      sf_utf8_span s (i + sf_scalar_width s i) (len s) := by
  rw [sf_utf8_span, dif_pos ⟨bytes, ⟨hi, by omega⟩, by omega⟩, dif_neg (show i ≠ len s by omega)]
  generalize sf_scalar_width s i = w
  by_cases h : w = 1
  · subst w; simp [show i + 1 ≤ len s by omega]
  by_cases h₂ : w = 2
  · subst w; by_cases fits : i + 2 ≤ len s <;> simp [fits]
  by_cases h₃ : w = 3
  · subst w; by_cases fits : i + 3 ≤ len s <;> simp [fits]
  by_cases h₄ : w = 4
  · subst w; by_cases fits : i + 4 ≤ len s <;> simp [fits]
  simp [h, h₂, h₃, h₄]
  omega

theorem atEnd (s : List Int) (bytes : Bytes s) : sf_utf8_span s (len s) (len s) := by
  rw [sf_utf8_span, dif_pos ⟨bytes, ⟨len_nonneg s, (by omega)⟩, (by omega)⟩, dif_pos rfl]
  trivial

-- Copy an entire valid suffix into t, immediately before an already valid suffix.
theorem prepend (s t : List Int) (i j : Int)
    (bs : Bytes s) (bt : Bytes t) (lo : 0 ≤ i) (hi : i ≤ len s) (start : 0 ≤ j)
    (space : len s - i ≤ len t - j)
    (read : ∀ k : Int, 0 ≤ k → i + k < len s → get t (j+k) = get s (i+k))
    (valid : sf_utf8_span s i (len s))
    (tail : sf_utf8_span t (j + (len s - i)) (len t)) :
    sf_utf8_span t j (len t) := by
  by_cases finished : i = len s
  · simpa [finished] using tail
  have lt : i < len s := by omega
  obtain ⟨pos, size, fits, rest⟩ := (scanStep s i bs lo lt).mp valid
  apply (scanStep t j bt start (by omega)).mpr
  rw [copyWidth s t i j lo lt start space read (by omega)]
  refine ⟨pos, size, by omega, ?_⟩
  let w := sf_scalar_width s i
  refine prepend s t (i + w) (j + w) bs bt (by omega) fits (by omega) (by omega) ?_ rest ?_
  · intro k hk hk'
    rw [Int.add_assoc, Int.add_assoc]
    exact read _ (by omega) (by omega)
  · rw [show j + w + (len s - (i + w)) = j + (len s - i) by omega]
    exact tail
termination_by (len s - i).toNat
decreasing_by omega

theorem utf8Concat (s t : List Int) (bs : Bytes s) (bt : Bytes t)
    (left : sf_utf8 s) (right : sf_utf8 t) : sf_utf8 (concat s t) := by
  have length := len_concat s t
  have nonneg := len_nonneg s
  have nt := len_nonneg t
  have bytes : Bytes (concat s t) := by
    intro i lo hi
    by_cases h : i < len s
    · rw [get_concat_left s t h]
      exact bs i lo h
    · rw [get_concat_right s t (by omega)]
      exact bt _ (by omega) (by omega)
  have suffix : sf_utf8_span (concat s t) (len s) (len (concat s t)) := by
    refine prepend t _ 0 (len s) bt bytes (by omega) nt nonneg (by omega) ?_ right ?_
    · intro k hk _
      rw [get_concat_right s t (by omega), show len s + k - len s = k by omega, Int.zero_add]
    · rw [show len s + (len t - 0) = len (concat s t) by omega]
      exact atEnd _ bytes
  refine prepend s _ 0 0 bs bytes (by omega) nonneg (by omega) (by omega) ?_ left ?_
  · intro k _ hk
    exact get_concat_left s t hk
  · simpa using suffix

-- Each theorem type below comes verbatim from the Ukehi bundle.
theorem copiedBytes : @string::string::String::try_clone#s12.assert.1@ := by
  intro s cr a v _ _ cw v' _ _ _ out copy
  intro _ _ empty _ init assign _ _ _ _ reserve _ _ after _ _ _ _ _ extend _ finish
  rw [finish, extend, after, reserve, assign, init, empty]
  rfl

theorem emptyPrefix : @string::string::String::try_from#s12.assert.1@ := by
  intros
  rfl

-- Reconstruct the bytes again without using the two proof assertions.
theorem fromText : @string::string::String::try_from#s15.postcondition.1@ := by
  intro text cr a v _ _ cw v' _ _ _ out copy data tag
  intro _ valid _ empty _ init assign _ _ _ _ reserve _ _ after _ _ _ _ _ extend _ finish _ pack _ success _
  have same : copy.elems = text := by
    rw [finish, extend, after, reserve, assign, init, empty]
    rfl
  rw [success, pack]
  constructor
  · intro _
    change copy.elems = text ∧ sf_utf8 copy.elems
    rw [same]
    exact ⟨rfl,valid⟩
  · intro bad
    exact (bad rfl).elim

theorem clone : @string::string::String::try_clone#s15.postcondition.1@ := by
  intro s cr a v _ _ cw v' _ _ _ out copy data tag
  intro _ _ empty _ init assign _ _ _ _ reserve _ _ after _ _ _ _ _ extend _ finish _ pack _ success _
  have same : copy.elems = sf_bytes s := by
    rw [finish, extend, after, reserve, assign, init, empty]
    rfl
  rw [success, pack]
  constructor
  · intro _
    change copy.elems = sf_bytes s ∧ (sf_utf8 copy.elems ↔ sf_utf8 (sf_bytes s))
    rw [same]
    exact ⟨rfl,Iff.rfl⟩
  · intro bad
    exact (bad rfl).elim

theorem push : @string::string::String::try_push_str#s11.postcondition.1@ := by
  intro s text _ _ reserved after _ _ _ extended result _
  intro bs bt valid _ _ _ reserve _ _ assign _ _ _ _ appendLemma _ extend _ finish _
  -- Discard the source lemma and prove UTF-8 validity directly from the inputs.
  change sf_utf8 (concat (sf_bytes after) text) at appendLemma
  clear appendLemma
  rw [finish]
  change sf_utf8 extended.elems
  rw [extend, assign]
  change sf_utf8 (concat reserved.elems text)
  rw [reserve]
  exact utf8Concat (sf_bytes s) text bs.2.2 bt.2.2 valid.1 valid.2

run_cmd do
  checkNativeProofAxioms ``utf8Concat
  checkNativeProofAxioms ``copiedBytes
  checkNativeProofAxioms ``emptyPrefix
  checkNativeProofAxioms ``fromText
  checkNativeProofAxioms ``clone
  checkNativeProofAxioms ``push

-- Every byte is in range, but omitting the input UTF-8 premise is unsound.
theorem invalidByte : ¬ sf_utf8 [255] := by
  have one : len ([255] : List Int) = 1 := rfl
  have bytes : Bytes [255] := by
    intro i h e
    rw [one] at e
    rw [show i = 0 by omega, get_cons_zero]
    decide
  intro bad
  have lt : 0 < len [255] := by decide
  have step := ((scanStep [255] 0 bytes (by omega) lt).mp bad).1
  have width : sf_scalar_width [255] 0 = 0 := by
    simp [sf_scalar_width, get_cons_zero]
  omega

theorem emptyIsValid : sf_utf8 [] := by
  exact atEnd [] (by intro i h e; rw [len_nil] at e; omega)

theorem invalidAppend : ¬ sf_utf8 (concat [] [255]) := invalidByte

-- Even the shortest valid nonempty input catches a dropped or duplicated copy.
theorem embeddedZero : sf_utf8 [0] ∧ concat [] ([] : List Int) ≠ [0] ∧
    concat [0] [0] ≠ [0] := by
  have one : len ([0] : List Int) = 1 := rfl
  have bytes : Bytes [0] := by
    intro i h e
    rw [one] at e
    rw [show i = 0 by omega, get_cons_zero]
    decide
  refine ⟨?_, by decide, by decide⟩
  apply (scanStep [0] 0 bytes (by omega) (by decide)).mpr
  have w : sf_scalar_width [0] 0 = 1 := by simp [sf_scalar_width, one, get_cons_zero]
  rw [w]
  exact ⟨by omega, by omega, by omega, atEnd [0] bytes⟩

run_cmd do
  checkNativeProofAxioms ``invalidAppend
  checkNativeProofAxioms ``emptyIsValid
  checkNativeProofAxioms ``embeddedZero

-- Exercise the actual scalar-width guards at the shortest two-byte input,
-- at the surrogate range and on either side of the Unicode upper limit.
theorem scalarBoundaries :
    sf_scalar_width [194] 0 = 0 ∧ sf_scalar_width [194, 128] 0 = 2 ∧
    sf_scalar_width [224, 128, 128] 0 = 0 ∧ sf_scalar_width [237, 160, 128] 0 = 0 ∧
    sf_scalar_width [244, 143, 191, 191] 0 = 4 ∧ sf_scalar_width [244, 144, 128, 128] 0 = 0 := by
  simp [sf_scalar_width, sf_cont, Makoto.Seq.get, Makoto.Seq.len, List.getD]

run_cmd do
  checkNativeProofAxioms ``scalarBoundaries

theorem byteAt : @string::string::String::byte_at#s2.postcondition.1@ := by
  intro _ _ _ _ _ _ _ index _ _ value _
  rw [value, index]
  rfl

theorem byteLength : @string::string::String::byte_len#s1.postcondition.1@ := by
  intro _ _ _ length _
  exact length

theorem newEmpty : @string::string::String::new#s2.postcondition.1@ := by
  intro _ _ _ _ empty _ assign construct _
  rw [construct, assign]
  exact empty

theorem newValid : @string::string::String::new#s2.postcondition.2@ := by
  intro buf _ _ _ empty _ assign construct _
  rw [construct, assign]
  change sf_utf8 buf.elems
  rw [empty]
  exact emptyIsValid

theorem cloneFailure : @string::string::String::try_clone#s10.postcondition.1@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ err _
  rw [err]
  exact ⟨fun bad => False.elim (absurd (show (1 : Int) = 0 from bad) (by decide)), fun _ => ⟨fun _ => trivial, fun bad => bad rfl⟩⟩

theorem fromFailure : @string::string::String::try_from#s10.postcondition.1@ := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ err _
  rw [err]
  exact ⟨fun bad => False.elim (absurd (show (1 : Int) = 0 from bad) (by decide)), fun _ => ⟨fun _ => trivial, fun bad => bad rfl⟩⟩

theorem failedPushValid : @string::string::String::try_push_str#s7.postcondition.1@ := by
  intro s _ _ _ reserved _ _ _ _ _ _
  intro _ _ valid _ _ _ reserve _ _ assign _ _ _ _ _ _
  rw [assign]
  change sf_utf8 reserved.elems
  rw [reserve]
  exact valid.1

theorem failedPushUnchanged : @string::string::String::try_push_str#s7.postcondition.2@ := by
  intro s _ _ _ reserved _ _ _ _ _ _
  intro _ _ _ _ _ _ reserve _ _ assign _ _ _ _ _ err
  rw [err, assign]
  refine ⟨?_, fun _ => ⟨fun _ => reserve, fun bad => bad rfl⟩⟩
  intro bad
  change (1 : Int) = 0 at bad
  contradiction

theorem pushContents : @string::string::String::try_push_str#s11.postcondition.2@ := by
  intro s text _ _ reserved after _ _ _ extended _ _
  intro _ _ _ _ _ _ reserve _ _ assign _ _ _ _ appendLemma _ extend _ finish success
  change sf_utf8 (concat (sf_bytes after) text) at appendLemma
  clear appendLemma
  rw [success, finish]
  refine ⟨fun _ => ?_, fun bad => False.elim (bad rfl)⟩
  change extended.elems = concat s.f_storage.elems text
  rw [extend, assign]
  change concat reserved.elems text = _
  rw [reserve]

run_cmd do
  checkNativeProofAxioms ``byteAt
  checkNativeProofAxioms ``byteLength
  checkNativeProofAxioms ``newEmpty
  checkNativeProofAxioms ``newValid
  checkNativeProofAxioms ``cloneFailure
  checkNativeProofAxioms ``fromFailure
  checkNativeProofAxioms ``failedPushValid
  checkNativeProofAxioms ``failedPushUnchanged
  checkNativeProofAxioms ``pushContents

end
end NativeProof.TextContracts
