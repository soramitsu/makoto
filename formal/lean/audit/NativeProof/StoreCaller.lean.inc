-- The demo and the test callers pass ASCII literals as str. At each
-- remaining byte the emitted width function must advance by exactly one.
namespace NativeProof.StoreCaller
open MakotoPkg MakotoPkg.m_string Makoto.V2 Makoto.Seq

private theorem asciiSpan (s : List Int) (ascii : ∀ n ∈ s, 0 ≤ n ∧ n < 128)
    (i : Int) (lo : 0 ≤ i) (hi : i ≤ len s) : sf_utf8_span s i (len s) := by
  have cell (j : Int) (a : 0 ≤ j) (b : j < len s) : 0 ≤ get s j ∧ get s j < 128 := by
    rw [get_eq_getElem s a b]
    exact ascii _ (List.getElem_mem _)
  have bs : ∀ j : Int, 0 ≤ j → j < len s → 0 ≤ get s j ∧ get s j ≤ 255 := by
    intro j a b
    have := cell j a b
    omega
  rw [sf_utf8_span, dif_pos ⟨bs, ⟨lo, hi⟩, Int.le_refl _⟩]
  by_cases done : i = len s
  · rw [dif_pos done]
    trivial
  · have width : sf_scalar_width s i = 1 := by
      rw [sf_scalar_width, if_neg (by omega), if_pos (cell i lo (by omega)).2]
    rw [dif_neg done, dif_pos width]
    exact asciiSpan s ascii (i + 1) (by omega) (by omega)
termination_by (len s - i).toNat
decreasing_by omega

theorem asciiUtf8 (s : List Int) (ascii : ∀ n ∈ s, 0 ≤ n ∧ n < 128) : sf_utf8 s :=
  asciiSpan s ascii 0 (by decide) (len_nonneg _)

theorem removedEmpty : @main::removed_empty#d.lemma.1@ := by
  intro before k _ _ _ empty flag
  have miss : ¬ Set.contains (Map.dom before) k = true := by
    simp [empty, Set.contains, Map.dom, Map.contains, Map.empty]
  exact ⟨fun yes => miss (flag.mp yes), miss⟩

theorem insertedLookup : @main::inserted_lookup#d.lemma.1@ := by
  iterate 8 intro
  intro inserted
  simp [inserted, Map.get, Set.contains, Map.dom, Map.contains, Map.insert]

theorem unchangedLookup : @main::unchanged_lookup#d.lemma.1@ := by
  iterate 8 intro
  intro same hit
  rw [same, hit]

-- The first put may have failed, leaving the original empty map.
theorem previousInsert : @main::previous_lookup#s1.precondition.1@ := by
  iterate 12 intro
  intro inserted _ same ok
  rw [same, inserted ok]

theorem previousMiss : @main::previous_lookup#s3.assert.1@ := by
  iterate 11 intro
  intro empty _ unchanged same _ _ failed
  simp [same, unchanged failed, empty, Set.contains, Map.dom, Map.contains, Map.empty]

theorem previousLookup : @main::previous_lookup#d.lemma.1@ := by
  intro _ _ _ _ _ first
  iterate 10 intro
  intro hit _ miss
  refine ⟨fun ok => (hit ok).1, fun no => ⟨miss, fun bad => ?_⟩⟩
  cases first with
  | v_Ok _ => exact no rfl
  | v_Err _ => exact bad rfl

-- The fallback expression from unwrap_spec is unreachable when the
-- successful read tag is in scope. Reconstruct Ok(r) from the projection.
theorem knownDefined : @main::known_lookup#d.spec_wf.1@ := by
  intros
  omega

theorem knownResult : @main::known_lookup#s0.assert.1@ := by
  intro _ _ _ r read
  iterate 6 intro
  intro post _
  obtain ⟨ok, eq⟩ := post
  rw [if_pos ok] at eq
  cases read with
  | v_Ok v =>
    change v = r at eq
    rw [eq]
  | v_Err _ => exact ((by decide : (1 : Int) ≠ 0) ok).elim

theorem knownLookup : @main::known_lookup#d.lemma.1@ := by
  intro table k _ r _
  iterate 5 intro
  intro hit _ lookup returned
  rw [returned] at lookup
  cases r with
  | none => exact (lookup.1 rfl) hit.2
  | some v =>
    have read : Map.get table k = some v.elems := lookup.1 rfl
    exact Option.some.inj (read.symm.trans hit.1)

-- Track the initialized map and the returned deletion flag into the
-- assertion for the absence of "nothing".
theorem deleteValid : @main::delete_of_an_absent_key_reports_false#s3.refinement.1@ := by
  iterate 10 intro
  intro store _ _
  exact store.2

theorem deleteLiteral : @main::delete_of_an_absent_key_reports_false#s3.precondition.1@ := by
  intros
  exact asciiUtf8 _ (by decide)

theorem deleteEmpty : @main::delete_of_an_absent_key_reports_false#s6.precondition.1@ := by
  iterate 12 intro
  intro empty _ read stored _ before
  iterate 12 intro
  rw [before, stored, read, empty.1]

theorem deleteFlag : @main::delete_of_an_absent_key_reports_false#s6.precondition.2@ := by
  iterate 17 intro
  intro before _ _ _ removed
  intro _ _ _ _ read stored ok was
  rw [stored, read] at ok
  rw [was, stored, read, before]
  exact (removed.1 ok).2

theorem deleteAbsent : @main::delete_of_an_absent_key_reports_false#s7.assert.1@ := by
  iterate 30 intro
  intro absent
  exact absent.1

theorem putValid : @main::put_then_get_returns_the_value#s3.refinement.1@ := by
  iterate 10 intro
  intro store _ _
  exact store.2

theorem putLiteral : @main::put_then_get_returns_the_value#s3.precondition.1@ := by
  intros
  exact asciiUtf8 _ (by decide)

theorem putView : @main::put_then_get_returns_the_value#s6.precondition.1@ := by
  iterate 16 intro
  intro before _ _ _ inserted
  intro _ _ _ _ _ updated read stored ok
  rw [stored, read] at ok
  rw [updated, before, inserted ok]

theorem getValid : @main::put_then_get_returns_the_value#s7.refinement.1@ := by
  iterate 19 intro
  intro valid
  iterate 6 intro
  intro updated _ _ _ _
  rw [updated]
  exact valid

theorem getLiteral : @main::put_then_get_returns_the_value#s7.precondition.1@ := by
  intros
  exact asciiUtf8 _ (by decide)

theorem occupied : @main::put_then_get_returns_the_value#s11.precondition.1@ := by
  intros
  assumption

theorem savedResult : @main::put_then_get_returns_the_value#s11.precondition.2@ := by
  iterate 41 intro
  intro saved _ ok payload _
  rw [saved, if_pos ok]
  exact ⟨ok, payload.symm⟩

theorem savedContract : @main::put_then_get_returns_the_value#s11.precondition.3@ := by
  iterate 37 intro
  intro lookup tmp read _ saved _ _ _ _
  rw [saved, read, tmp]
  exact lookup

-- Follow the result of get directly. The final known_lookup conclusion
-- is unnecessary once the present-key fact is paired with the read.
theorem returnedBytes : @main::put_then_get_returns_the_value#s12.assert.1@ := by
  iterate 13 intro
  intro r
  iterate 21 intro
  intro hit _ lookup tmp read _ _ _ ok payload _ _
  rw [read, tmp] at ok payload
  have observed := lookup.1 ok
  rw [← payload] at observed
  cases r with
  | none => exact observed hit.2
  | some v =>
    rw [hit.1] at observed
    exact Option.some.inj observed.symm

run_cmd do
  checkNativeProofAxioms ``asciiUtf8
  checkNativeProofAxioms ``removedEmpty
  checkNativeProofAxioms ``insertedLookup
  checkNativeProofAxioms ``unchangedLookup
  checkNativeProofAxioms ``previousInsert
  checkNativeProofAxioms ``previousMiss
  checkNativeProofAxioms ``previousLookup
  checkNativeProofAxioms ``knownDefined
  checkNativeProofAxioms ``knownResult
  checkNativeProofAxioms ``knownLookup
  checkNativeProofAxioms ``deleteValid
  checkNativeProofAxioms ``deleteLiteral
  checkNativeProofAxioms ``deleteEmpty
  checkNativeProofAxioms ``deleteFlag
  checkNativeProofAxioms ``deleteAbsent
  checkNativeProofAxioms ``putValid
  checkNativeProofAxioms ``putLiteral
  checkNativeProofAxioms ``putView
  checkNativeProofAxioms ``getValid
  checkNativeProofAxioms ``getLiteral
  checkNativeProofAxioms ``occupied
  checkNativeProofAxioms ``savedResult
  checkNativeProofAxioms ``savedContract
  checkNativeProofAxioms ``returnedBytes

end NativeProof.StoreCaller
