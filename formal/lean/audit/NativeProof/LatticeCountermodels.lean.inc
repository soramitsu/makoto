
namespace OrdinaryCountermodels
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option linter.unusedVariables false

-- Check the entire integer-indexed bounds hypothesis, including the
-- default for out-of-range indices. No observed answer enters a proof.
theorem bounds {xs : List Int} {m e : Int}
    (h : xs.all (fun x => decide (0 ≤ x ∧ x ≤ m)) = true) (hm : 0 ≤ m) :
    ∀ i : Int, 0 ≤ i → i < e → (0 ≤ Makoto.Seq.get xs i ∧ Makoto.Seq.get xs i ≤ m) := by
  intro i hi _
  unfold Makoto.Seq.get
  rw [if_pos hi, List.getD_eq_getElem?_getD]
  cases hval : xs[i.toNat]? with
  | none => exact ⟨by decide, hm⟩
  | some a =>
    exact of_decide_eq_true (List.all_eq_true.mp h a (List.mem_of_getElem? hval))

abbrev zeros : List Int := List.replicate 256 0
abbrev one := Makoto.Seq.update zeros 0 1
abbrev two := Makoto.Seq.update one 1 2
abbrev oversized := Makoto.Seq.update two 255 8
abbrev initial : List Int := List.replicate 98 151
abbrev packed := Makoto.Seq.update initial 1 17
abbrev repeated : List Int := List.replicate 256 4095
abbrev first := Makoto.Seq.update repeated 0 3328
abbrev both := Makoto.Seq.update first 1 3329
abbrev blank : List Int := List.replicate 384 0

theorem negative_s8 : ¬ (
-- statement polynomial_encoding::bit_order_offset_and_atomic_refusal#s8.assert.1
) := by
  intro h
  have bad := h zeros 0 one 1 two initial false initial initial false false
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    ⟨by decide, by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
  exact absurd bad (by decide)

#print axioms negative_s8

theorem negative_s12 : ¬ (
-- statement polynomial_encoding::bit_order_offset_and_atomic_refusal#s12.assert.1
) := by
  intro h
  have bad := h zeros 0 one 1 two initial true packed packed true true zeros false zeros zeros false false
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    ⟨by decide, by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
  exact absurd bad (by decide)

#print axioms negative_s12

theorem negative_s22 : ¬ (
-- statement polynomial_encoding::bit_order_offset_and_atomic_refusal#s22.assert.1
) := by
  intro h
  have bad := h zeros 0 one 1 two initial true packed packed true true zeros true two two true true 255 oversized packed true packed packed true true false two two false false false two two false false
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    ⟨by decide, by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    ⟨by decide, by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
  exact absurd bad (by decide)

#print axioms negative_s22

theorem negative_s11 : ¬ (
-- statement polynomial_encoding::canonical_residues_and_unreduced_bits#s11.assert.1
) := by
  intro h
  have bad := h repeated 0 first 1 both blank false blank blank false false zeros false zeros zeros false false
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    ⟨by decide, by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
  exact absurd bad (by decide)

#print axioms negative_s11

theorem negative_s14 : ¬ (
-- statement polynomial_encoding::canonical_residues_and_unreduced_bits#s14.assert.1
) := by
  intro h
  have bad := h repeated 0 first 1 both blank true blank blank true true zeros true both both true true false both both false false
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    ⟨by decide, by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    ⟨by decide, bounds (by decide) (by decide)⟩
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
  exact absurd bad (by decide)

#print axioms negative_s14

end OrdinaryCountermodels
