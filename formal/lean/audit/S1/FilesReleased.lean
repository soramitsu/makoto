import FilesKernel

/-! Original released FILES statements in obligation order. The driver
    recomputes every goal digest from the literal text of its Lean type. -/
namespace Makoto.S1.Files.Released
set_option autoImplicit false

/-- main::expected#s1.postcondition.1 -/
theorem expected :
∀ (x0_byte : Int) (t0_0 : Bool),
  (h1 : ((0 : Int) ≤ x0_byte) ∧ (x0_byte ≤ (255 : Int))) →
  (h2 : t0_0 = (decide (x0_byte = (37 : Int)))) →
  (t0_0 = true) ↔ (x0_byte = (37 : Int)) := by
  intro _ _
  intro _ h2
  simp [h2]

/-- main::files#s2.assert.1 -/
theorem temporary :
∀ (cr0 : Int) (t0_0 : Int) (x0_h : Int),
  (h1 : ((-9223372036854775808 : Int) ≤ cr0) ∧ (cr0 ≤ (9223372036854775807 : Int))) →
  (h2 : (((-4095 : Int) ≤ cr0) ∧ (cr0 ≤ (-1 : Int))) ∨ (cr0 ≥ (1 : Int))) →
  (h3 : t0_0 = cr0) →
  (h4 : x0_h = t0_0) →
  (h5 : ((-9223372036854775808 : Int) ≤ x0_h) ∧ (x0_h ≤ (9223372036854775807 : Int))) →
  x0_h ≠ (0 : Int) := by
  intro _ _ _
  intro _ h2 h3 h4 _
  exact nonzero h2 h3 h4

/-- main::files#s10.assert.1 -/
theorem writeStatus :
∀ (cr0 : Int) (t0_0 : Int) (x0_h : Int) (t1_0 : Bool) (x0_a : List Int) (x0_b : List Int) (cr8 : Int) (t2_0 : Int) (x0_w : Int),
  (h1 : ((-9223372036854775808 : Int) ≤ cr0) ∧ (cr0 ≤ (9223372036854775807 : Int))) →
  (h2 : (((-4095 : Int) ≤ cr0) ∧ (cr0 ≤ (-1 : Int))) ∨ (cr0 ≥ (1 : Int))) →
  (h3 : t0_0 = cr0) →
  (h4 : x0_h = t0_0) →
  (h5 : ((-9223372036854775808 : Int) ≤ x0_h) ∧ (x0_h ≤ (9223372036854775807 : Int))) →
  (h6 : x0_h ≠ (0 : Int)) →
  (h7 : t1_0 = (decide (x0_h < (0 : Int)))) →
  (h8 : t1_0 = false) →
  (h9 : x0_a = ([(1 : Int), (37 : Int), (3 : Int)] : List Int)) →
  (h10 : ((Makoto.Seq.len x0_a) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int)))))) →
  (h11 : x0_b = (List.replicate (3 : Nat) (7 : Int))) →
  (h12 : ((Makoto.Seq.len x0_b) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b w0)) ∧ ((Makoto.Seq.get x0_b w0) ≤ (255 : Int)))))) →
  (h13 : ((-9223372036854775808 : Int) ≤ cr8) ∧ (cr8 ≤ (9223372036854775807 : Int))) →
  (h14 : (((-4095 : Int) ≤ cr8) ∧ (cr8 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr8) ∧ (cr8 ≤ (1 : Int)))) →
  (h15 : t2_0 = cr8) →
  (h16 : x0_w = t2_0) →
  (h17 : ((-9223372036854775808 : Int) ≤ x0_w) ∧ (x0_w ≤ (9223372036854775807 : Int))) →
  x0_w ≤ (1 : Int) := by
  intro _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ h14 h15 h16 _
  exact (count (by decide) h14 h15 h16).2

/-- main::files#s13.assert.1 -/
theorem readStatus :
∀ (cr0 : Int) (t0_0 : Int) (x0_h : Int) (t1_0 : Bool) (x0_a : List Int) (x0_b : List Int) (cr8 : Int) (t2_0 : Int) (x0_w : Int) (cr11 : Int) (cw11_0 : List Int) (w11 : List Int) (x1_b : List Int) (t3_0 : Int) (x0_r : Int),
  (h1 : ((-9223372036854775808 : Int) ≤ cr0) ∧ (cr0 ≤ (9223372036854775807 : Int))) →
  (h2 : (((-4095 : Int) ≤ cr0) ∧ (cr0 ≤ (-1 : Int))) ∨ (cr0 ≥ (1 : Int))) →
  (h3 : t0_0 = cr0) →
  (h4 : x0_h = t0_0) →
  (h5 : ((-9223372036854775808 : Int) ≤ x0_h) ∧ (x0_h ≤ (9223372036854775807 : Int))) →
  (h6 : x0_h ≠ (0 : Int)) →
  (h7 : t1_0 = (decide (x0_h < (0 : Int)))) →
  (h8 : t1_0 = false) →
  (h9 : x0_a = ([(1 : Int), (37 : Int), (3 : Int)] : List Int)) →
  (h10 : ((Makoto.Seq.len x0_a) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int)))))) →
  (h11 : x0_b = (List.replicate (3 : Nat) (7 : Int))) →
  (h12 : ((Makoto.Seq.len x0_b) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b w0)) ∧ ((Makoto.Seq.get x0_b w0) ≤ (255 : Int)))))) →
  (h13 : ((-9223372036854775808 : Int) ≤ cr8) ∧ (cr8 ≤ (9223372036854775807 : Int))) →
  (h14 : (((-4095 : Int) ≤ cr8) ∧ (cr8 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr8) ∧ (cr8 ≤ (1 : Int)))) →
  (h15 : t2_0 = cr8) →
  (h16 : x0_w = t2_0) →
  (h17 : ((-9223372036854775808 : Int) ≤ x0_w) ∧ (x0_w ≤ (9223372036854775807 : Int))) →
  (h18 : x0_w ≤ (1 : Int)) →
  (h19 : ((-9223372036854775808 : Int) ≤ cr11) ∧ (cr11 ≤ (9223372036854775807 : Int))) →
  (h20 : ((0 : Int) ≤ (Makoto.Seq.len cw11_0)) ∧ (((Makoto.Seq.len cw11_0) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw11_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw11_0 w0)) ∧ ((Makoto.Seq.get cw11_0 w0) ≤ (255 : Int))))))) →
  (h21 : (Makoto.Seq.len cw11_0) = (Makoto.Seq.len x0_b)) →
  (h22 : (((-4095 : Int) ≤ cr11) ∧ (cr11 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr11) ∧ (cr11 ≤ (1 : Int)))) →
  (h23 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len w11)) → (((0 : Int) ≤ (Makoto.Seq.get w11 w0)) ∧ ((Makoto.Seq.get w11 w0) ≤ (255 : Int))))) →
  (h24 : (((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b)))) → ((Makoto.Seq.len w11) = (((1 : Int) + (1 : Int)) - (1 : Int)))) →
  (h25 : (((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b)))) → (cw11_0 = (Makoto.V2.list_splice x0_b (1 : Int) ((1 : Int) + (1 : Int)) w11))) →
  (h26 : (¬(((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b))))) → ((cw11_0 = x0_b) ∧ (cr11 < (0 : Int)))) →
  (h27 : x1_b = cw11_0) →
  (h28 : t3_0 = cr11) →
  (h29 : x0_r = t3_0) →
  (h30 : ((-9223372036854775808 : Int) ≤ x0_r) ∧ (x0_r ≤ (9223372036854775807 : Int))) →
  (x0_r ≥ (-4095 : Int)) ∧ (x0_r ≤ (1 : Int)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h22 _ _ _ _ _ h28 h29 _
  exact count (by decide) h22 h28 h29

/-- main::files#s14.spec_wf.1 -/
theorem firstIndex :
∀ (cr0 : Int) (t0_0 : Int) (x0_h : Int) (t1_0 : Bool) (x0_a : List Int) (x0_b : List Int) (cr8 : Int) (t2_0 : Int) (x0_w : Int) (cr11 : Int) (cw11_0 : List Int) (w11 : List Int) (x1_b : List Int) (t3_0 : Int) (x0_r : Int),
  (h1 : ((-9223372036854775808 : Int) ≤ cr0) ∧ (cr0 ≤ (9223372036854775807 : Int))) →
  (h2 : (((-4095 : Int) ≤ cr0) ∧ (cr0 ≤ (-1 : Int))) ∨ (cr0 ≥ (1 : Int))) →
  (h3 : t0_0 = cr0) →
  (h4 : x0_h = t0_0) →
  (h5 : ((-9223372036854775808 : Int) ≤ x0_h) ∧ (x0_h ≤ (9223372036854775807 : Int))) →
  (h6 : x0_h ≠ (0 : Int)) →
  (h7 : t1_0 = (decide (x0_h < (0 : Int)))) →
  (h8 : t1_0 = false) →
  (h9 : x0_a = ([(1 : Int), (37 : Int), (3 : Int)] : List Int)) →
  (h10 : ((Makoto.Seq.len x0_a) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int)))))) →
  (h11 : x0_b = (List.replicate (3 : Nat) (7 : Int))) →
  (h12 : ((Makoto.Seq.len x0_b) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b w0)) ∧ ((Makoto.Seq.get x0_b w0) ≤ (255 : Int)))))) →
  (h13 : ((-9223372036854775808 : Int) ≤ cr8) ∧ (cr8 ≤ (9223372036854775807 : Int))) →
  (h14 : (((-4095 : Int) ≤ cr8) ∧ (cr8 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr8) ∧ (cr8 ≤ (1 : Int)))) →
  (h15 : t2_0 = cr8) →
  (h16 : x0_w = t2_0) →
  (h17 : ((-9223372036854775808 : Int) ≤ x0_w) ∧ (x0_w ≤ (9223372036854775807 : Int))) →
  (h18 : x0_w ≤ (1 : Int)) →
  (h19 : ((-9223372036854775808 : Int) ≤ cr11) ∧ (cr11 ≤ (9223372036854775807 : Int))) →
  (h20 : ((0 : Int) ≤ (Makoto.Seq.len cw11_0)) ∧ (((Makoto.Seq.len cw11_0) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw11_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw11_0 w0)) ∧ ((Makoto.Seq.get cw11_0 w0) ≤ (255 : Int))))))) →
  (h21 : (Makoto.Seq.len cw11_0) = (Makoto.Seq.len x0_b)) →
  (h22 : (((-4095 : Int) ≤ cr11) ∧ (cr11 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr11) ∧ (cr11 ≤ (1 : Int)))) →
  (h23 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len w11)) → (((0 : Int) ≤ (Makoto.Seq.get w11 w0)) ∧ ((Makoto.Seq.get w11 w0) ≤ (255 : Int))))) →
  (h24 : (((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b)))) → ((Makoto.Seq.len w11) = (((1 : Int) + (1 : Int)) - (1 : Int)))) →
  (h25 : (((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b)))) → (cw11_0 = (Makoto.V2.list_splice x0_b (1 : Int) ((1 : Int) + (1 : Int)) w11))) →
  (h26 : (¬(((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b))))) → ((cw11_0 = x0_b) ∧ (cr11 < (0 : Int)))) →
  (h27 : x1_b = cw11_0) →
  (h28 : t3_0 = cr11) →
  (h29 : x0_r = t3_0) →
  (h30 : ((-9223372036854775808 : Int) ≤ x0_r) ∧ (x0_r ≤ (9223372036854775807 : Int))) →
  (h31 : (x0_r ≥ (-4095 : Int)) ∧ (x0_r ≤ (1 : Int))) →
  ((0 : Int) ≤ (0 : Int)) ∧ ((0 : Int) < (Makoto.Seq.len x1_b)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ h12 _ _ _ _ _ _ _ _ h21 _ _ _ _ _ h27 _ _ _ _
  rw [returnedLength h12.1 h21 h27]
  decide

/-- main::files#s14.spec_wf.2 -/
theorem lastIndex :
∀ (cr0 : Int) (t0_0 : Int) (x0_h : Int) (t1_0 : Bool) (x0_a : List Int) (x0_b : List Int) (cr8 : Int) (t2_0 : Int) (x0_w : Int) (cr11 : Int) (cw11_0 : List Int) (w11 : List Int) (x1_b : List Int) (t3_0 : Int) (x0_r : Int),
  (h1 : ((-9223372036854775808 : Int) ≤ cr0) ∧ (cr0 ≤ (9223372036854775807 : Int))) →
  (h2 : (((-4095 : Int) ≤ cr0) ∧ (cr0 ≤ (-1 : Int))) ∨ (cr0 ≥ (1 : Int))) →
  (h3 : t0_0 = cr0) →
  (h4 : x0_h = t0_0) →
  (h5 : ((-9223372036854775808 : Int) ≤ x0_h) ∧ (x0_h ≤ (9223372036854775807 : Int))) →
  (h6 : x0_h ≠ (0 : Int)) →
  (h7 : t1_0 = (decide (x0_h < (0 : Int)))) →
  (h8 : t1_0 = false) →
  (h9 : x0_a = ([(1 : Int), (37 : Int), (3 : Int)] : List Int)) →
  (h10 : ((Makoto.Seq.len x0_a) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int)))))) →
  (h11 : x0_b = (List.replicate (3 : Nat) (7 : Int))) →
  (h12 : ((Makoto.Seq.len x0_b) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b w0)) ∧ ((Makoto.Seq.get x0_b w0) ≤ (255 : Int)))))) →
  (h13 : ((-9223372036854775808 : Int) ≤ cr8) ∧ (cr8 ≤ (9223372036854775807 : Int))) →
  (h14 : (((-4095 : Int) ≤ cr8) ∧ (cr8 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr8) ∧ (cr8 ≤ (1 : Int)))) →
  (h15 : t2_0 = cr8) →
  (h16 : x0_w = t2_0) →
  (h17 : ((-9223372036854775808 : Int) ≤ x0_w) ∧ (x0_w ≤ (9223372036854775807 : Int))) →
  (h18 : x0_w ≤ (1 : Int)) →
  (h19 : ((-9223372036854775808 : Int) ≤ cr11) ∧ (cr11 ≤ (9223372036854775807 : Int))) →
  (h20 : ((0 : Int) ≤ (Makoto.Seq.len cw11_0)) ∧ (((Makoto.Seq.len cw11_0) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw11_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw11_0 w0)) ∧ ((Makoto.Seq.get cw11_0 w0) ≤ (255 : Int))))))) →
  (h21 : (Makoto.Seq.len cw11_0) = (Makoto.Seq.len x0_b)) →
  (h22 : (((-4095 : Int) ≤ cr11) ∧ (cr11 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr11) ∧ (cr11 ≤ (1 : Int)))) →
  (h23 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len w11)) → (((0 : Int) ≤ (Makoto.Seq.get w11 w0)) ∧ ((Makoto.Seq.get w11 w0) ≤ (255 : Int))))) →
  (h24 : (((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b)))) → ((Makoto.Seq.len w11) = (((1 : Int) + (1 : Int)) - (1 : Int)))) →
  (h25 : (((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b)))) → (cw11_0 = (Makoto.V2.list_splice x0_b (1 : Int) ((1 : Int) + (1 : Int)) w11))) →
  (h26 : (¬(((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b))))) → ((cw11_0 = x0_b) ∧ (cr11 < (0 : Int)))) →
  (h27 : x1_b = cw11_0) →
  (h28 : t3_0 = cr11) →
  (h29 : x0_r = t3_0) →
  (h30 : ((-9223372036854775808 : Int) ≤ x0_r) ∧ (x0_r ≤ (9223372036854775807 : Int))) →
  (h31 : (x0_r ≥ (-4095 : Int)) ∧ (x0_r ≤ (1 : Int))) →
  (h32 : (Makoto.Seq.get x1_b (0 : Int)) = (7 : Int)) →
  ((0 : Int) ≤ (2 : Int)) ∧ ((2 : Int) < (Makoto.Seq.len x1_b)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ h12 _ _ _ _ _ _ _ _ h21 _ _ _ _ _ h27 _ _ _ _ _
  rw [returnedLength h12.1 h21 h27]
  decide

/-- main::files#s14.assert.1 -/
theorem protectedBytes :
∀ (cr0 : Int) (t0_0 : Int) (x0_h : Int) (t1_0 : Bool) (x0_a : List Int) (x0_b : List Int) (cr8 : Int) (t2_0 : Int) (x0_w : Int) (cr11 : Int) (cw11_0 : List Int) (w11 : List Int) (x1_b : List Int) (t3_0 : Int) (x0_r : Int),
  (h1 : ((-9223372036854775808 : Int) ≤ cr0) ∧ (cr0 ≤ (9223372036854775807 : Int))) →
  (h2 : (((-4095 : Int) ≤ cr0) ∧ (cr0 ≤ (-1 : Int))) ∨ (cr0 ≥ (1 : Int))) →
  (h3 : t0_0 = cr0) →
  (h4 : x0_h = t0_0) →
  (h5 : ((-9223372036854775808 : Int) ≤ x0_h) ∧ (x0_h ≤ (9223372036854775807 : Int))) →
  (h6 : x0_h ≠ (0 : Int)) →
  (h7 : t1_0 = (decide (x0_h < (0 : Int)))) →
  (h8 : t1_0 = false) →
  (h9 : x0_a = ([(1 : Int), (37 : Int), (3 : Int)] : List Int)) →
  (h10 : ((Makoto.Seq.len x0_a) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int)))))) →
  (h11 : x0_b = (List.replicate (3 : Nat) (7 : Int))) →
  (h12 : ((Makoto.Seq.len x0_b) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b w0)) ∧ ((Makoto.Seq.get x0_b w0) ≤ (255 : Int)))))) →
  (h13 : ((-9223372036854775808 : Int) ≤ cr8) ∧ (cr8 ≤ (9223372036854775807 : Int))) →
  (h14 : (((-4095 : Int) ≤ cr8) ∧ (cr8 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr8) ∧ (cr8 ≤ (1 : Int)))) →
  (h15 : t2_0 = cr8) →
  (h16 : x0_w = t2_0) →
  (h17 : ((-9223372036854775808 : Int) ≤ x0_w) ∧ (x0_w ≤ (9223372036854775807 : Int))) →
  (h18 : x0_w ≤ (1 : Int)) →
  (h19 : ((-9223372036854775808 : Int) ≤ cr11) ∧ (cr11 ≤ (9223372036854775807 : Int))) →
  (h20 : ((0 : Int) ≤ (Makoto.Seq.len cw11_0)) ∧ (((Makoto.Seq.len cw11_0) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw11_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw11_0 w0)) ∧ ((Makoto.Seq.get cw11_0 w0) ≤ (255 : Int))))))) →
  (h21 : (Makoto.Seq.len cw11_0) = (Makoto.Seq.len x0_b)) →
  (h22 : (((-4095 : Int) ≤ cr11) ∧ (cr11 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr11) ∧ (cr11 ≤ (1 : Int)))) →
  (h23 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len w11)) → (((0 : Int) ≤ (Makoto.Seq.get w11 w0)) ∧ ((Makoto.Seq.get w11 w0) ≤ (255 : Int))))) →
  (h24 : (((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b)))) → ((Makoto.Seq.len w11) = (((1 : Int) + (1 : Int)) - (1 : Int)))) →
  (h25 : (((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b)))) → (cw11_0 = (Makoto.V2.list_splice x0_b (1 : Int) ((1 : Int) + (1 : Int)) w11))) →
  (h26 : (¬(((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b))))) → ((cw11_0 = x0_b) ∧ (cr11 < (0 : Int)))) →
  (h27 : x1_b = cw11_0) →
  (h28 : t3_0 = cr11) →
  (h29 : x0_r = t3_0) →
  (h30 : ((-9223372036854775808 : Int) ≤ x0_r) ∧ (x0_r ≤ (9223372036854775807 : Int))) →
  (h31 : (x0_r ≥ (-4095 : Int)) ∧ (x0_r ≤ (1 : Int))) →
  ((Makoto.Seq.get x1_b (0 : Int)) = (7 : Int)) ∧ ((Makoto.Seq.get x1_b (2 : Int)) = (7 : Int)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ h11 _ _ _ _ _ _ _ _ _ _ _ _ h24 h25 _ h27 _ _ _ _
  exact readFrame h11 h24 h25 h27

/-- main::files#s17.assert.1 -/
theorem closeStatus :
∀ (cr0 : Int) (t0_0 : Int) (x0_h : Int) (t1_0 : Bool) (x0_a : List Int) (x0_b : List Int) (cr8 : Int) (t2_0 : Int) (x0_w : Int) (cr11 : Int) (cw11_0 : List Int) (w11 : List Int) (x1_b : List Int) (t3_0 : Int) (x0_r : Int) (cr15 : Int) (t4_0 : Int) (x0_c : Int),
  (h1 : ((-9223372036854775808 : Int) ≤ cr0) ∧ (cr0 ≤ (9223372036854775807 : Int))) →
  (h2 : (((-4095 : Int) ≤ cr0) ∧ (cr0 ≤ (-1 : Int))) ∨ (cr0 ≥ (1 : Int))) →
  (h3 : t0_0 = cr0) →
  (h4 : x0_h = t0_0) →
  (h5 : ((-9223372036854775808 : Int) ≤ x0_h) ∧ (x0_h ≤ (9223372036854775807 : Int))) →
  (h6 : x0_h ≠ (0 : Int)) →
  (h7 : t1_0 = (decide (x0_h < (0 : Int)))) →
  (h8 : t1_0 = false) →
  (h9 : x0_a = ([(1 : Int), (37 : Int), (3 : Int)] : List Int)) →
  (h10 : ((Makoto.Seq.len x0_a) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int)))))) →
  (h11 : x0_b = (List.replicate (3 : Nat) (7 : Int))) →
  (h12 : ((Makoto.Seq.len x0_b) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b w0)) ∧ ((Makoto.Seq.get x0_b w0) ≤ (255 : Int)))))) →
  (h13 : ((-9223372036854775808 : Int) ≤ cr8) ∧ (cr8 ≤ (9223372036854775807 : Int))) →
  (h14 : (((-4095 : Int) ≤ cr8) ∧ (cr8 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr8) ∧ (cr8 ≤ (1 : Int)))) →
  (h15 : t2_0 = cr8) →
  (h16 : x0_w = t2_0) →
  (h17 : ((-9223372036854775808 : Int) ≤ x0_w) ∧ (x0_w ≤ (9223372036854775807 : Int))) →
  (h18 : x0_w ≤ (1 : Int)) →
  (h19 : ((-9223372036854775808 : Int) ≤ cr11) ∧ (cr11 ≤ (9223372036854775807 : Int))) →
  (h20 : ((0 : Int) ≤ (Makoto.Seq.len cw11_0)) ∧ (((Makoto.Seq.len cw11_0) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw11_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw11_0 w0)) ∧ ((Makoto.Seq.get cw11_0 w0) ≤ (255 : Int))))))) →
  (h21 : (Makoto.Seq.len cw11_0) = (Makoto.Seq.len x0_b)) →
  (h22 : (((-4095 : Int) ≤ cr11) ∧ (cr11 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr11) ∧ (cr11 ≤ (1 : Int)))) →
  (h23 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len w11)) → (((0 : Int) ≤ (Makoto.Seq.get w11 w0)) ∧ ((Makoto.Seq.get w11 w0) ≤ (255 : Int))))) →
  (h24 : (((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b)))) → ((Makoto.Seq.len w11) = (((1 : Int) + (1 : Int)) - (1 : Int)))) →
  (h25 : (((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b)))) → (cw11_0 = (Makoto.V2.list_splice x0_b (1 : Int) ((1 : Int) + (1 : Int)) w11))) →
  (h26 : (¬(((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b))))) → ((cw11_0 = x0_b) ∧ (cr11 < (0 : Int)))) →
  (h27 : x1_b = cw11_0) →
  (h28 : t3_0 = cr11) →
  (h29 : x0_r = t3_0) →
  (h30 : ((-9223372036854775808 : Int) ≤ x0_r) ∧ (x0_r ≤ (9223372036854775807 : Int))) →
  (h31 : (x0_r ≥ (-4095 : Int)) ∧ (x0_r ≤ (1 : Int))) →
  (h32 : ((Makoto.Seq.get x1_b (0 : Int)) = (7 : Int)) ∧ ((Makoto.Seq.get x1_b (2 : Int)) = (7 : Int))) →
  (h33 : ((-9223372036854775808 : Int) ≤ cr15) ∧ (cr15 ≤ (9223372036854775807 : Int))) →
  (h34 : (((-4095 : Int) ≤ cr15) ∧ (cr15 ≤ (-1 : Int))) ∨ (cr15 = (0 : Int))) →
  (h35 : t4_0 = cr15) →
  (h36 : x0_c = t4_0) →
  (h37 : ((-9223372036854775808 : Int) ≤ x0_c) ∧ (x0_c ≤ (9223372036854775807 : Int))) →
  x0_c ≤ (0 : Int) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h34 h35 h36 _
  exact nonpositive h34 h35 h36

/-- main::files#s28.bounds.1 -/
theorem middleIndex :
∀ (cr0 : Int) (t0_0 : Int) (x0_h : Int) (t1_0 : Bool) (x0_a : List Int) (x0_b : List Int) (cr8 : Int) (t2_0 : Int) (x0_w : Int) (cr11 : Int) (cw11_0 : List Int) (w11 : List Int) (x1_b : List Int) (t3_0 : Int) (x0_r : Int) (cr15 : Int) (t4_0 : Int) (x0_c : Int) (t5_0 : Bool) (t7_0 : Bool) (t6_0 : Bool) (t6_1 : Bool) (t6_2 : Bool) (t9_0 : Bool) (t8_0 : Bool) (t8_1 : Bool) (t8_2 : Bool),
  (h1 : ((-9223372036854775808 : Int) ≤ cr0) ∧ (cr0 ≤ (9223372036854775807 : Int))) →
  (h2 : (((-4095 : Int) ≤ cr0) ∧ (cr0 ≤ (-1 : Int))) ∨ (cr0 ≥ (1 : Int))) →
  (h3 : t0_0 = cr0) →
  (h4 : x0_h = t0_0) →
  (h5 : ((-9223372036854775808 : Int) ≤ x0_h) ∧ (x0_h ≤ (9223372036854775807 : Int))) →
  (h6 : x0_h ≠ (0 : Int)) →
  (h7 : t1_0 = (decide (x0_h < (0 : Int)))) →
  (h8 : t1_0 = false) →
  (h9 : x0_a = ([(1 : Int), (37 : Int), (3 : Int)] : List Int)) →
  (h10 : ((Makoto.Seq.len x0_a) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_a w0)) ∧ ((Makoto.Seq.get x0_a w0) ≤ (255 : Int)))))) →
  (h11 : x0_b = (List.replicate (3 : Nat) (7 : Int))) →
  (h12 : ((Makoto.Seq.len x0_b) = (3 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (3 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b w0)) ∧ ((Makoto.Seq.get x0_b w0) ≤ (255 : Int)))))) →
  (h13 : ((-9223372036854775808 : Int) ≤ cr8) ∧ (cr8 ≤ (9223372036854775807 : Int))) →
  (h14 : (((-4095 : Int) ≤ cr8) ∧ (cr8 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr8) ∧ (cr8 ≤ (1 : Int)))) →
  (h15 : t2_0 = cr8) →
  (h16 : x0_w = t2_0) →
  (h17 : ((-9223372036854775808 : Int) ≤ x0_w) ∧ (x0_w ≤ (9223372036854775807 : Int))) →
  (h18 : x0_w ≤ (1 : Int)) →
  (h19 : ((-9223372036854775808 : Int) ≤ cr11) ∧ (cr11 ≤ (9223372036854775807 : Int))) →
  (h20 : ((0 : Int) ≤ (Makoto.Seq.len cw11_0)) ∧ (((Makoto.Seq.len cw11_0) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw11_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw11_0 w0)) ∧ ((Makoto.Seq.get cw11_0 w0) ≤ (255 : Int))))))) →
  (h21 : (Makoto.Seq.len cw11_0) = (Makoto.Seq.len x0_b)) →
  (h22 : (((-4095 : Int) ≤ cr11) ∧ (cr11 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr11) ∧ (cr11 ≤ (1 : Int)))) →
  (h23 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len w11)) → (((0 : Int) ≤ (Makoto.Seq.get w11 w0)) ∧ ((Makoto.Seq.get w11 w0) ≤ (255 : Int))))) →
  (h24 : (((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b)))) → ((Makoto.Seq.len w11) = (((1 : Int) + (1 : Int)) - (1 : Int)))) →
  (h25 : (((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b)))) → (cw11_0 = (Makoto.V2.list_splice x0_b (1 : Int) ((1 : Int) + (1 : Int)) w11))) →
  (h26 : (¬(((0 : Int) ≤ (1 : Int)) ∧ (((1 : Int) ≤ ((1 : Int) + (1 : Int))) ∧ (((1 : Int) + (1 : Int)) ≤ (Makoto.Seq.len x0_b))))) → ((cw11_0 = x0_b) ∧ (cr11 < (0 : Int)))) →
  (h27 : x1_b = cw11_0) →
  (h28 : t3_0 = cr11) →
  (h29 : x0_r = t3_0) →
  (h30 : ((-9223372036854775808 : Int) ≤ x0_r) ∧ (x0_r ≤ (9223372036854775807 : Int))) →
  (h31 : (x0_r ≥ (-4095 : Int)) ∧ (x0_r ≤ (1 : Int))) →
  (h32 : ((Makoto.Seq.get x1_b (0 : Int)) = (7 : Int)) ∧ ((Makoto.Seq.get x1_b (2 : Int)) = (7 : Int))) →
  (h33 : ((-9223372036854775808 : Int) ≤ cr15) ∧ (cr15 ≤ (9223372036854775807 : Int))) →
  (h34 : (((-4095 : Int) ≤ cr15) ∧ (cr15 ≤ (-1 : Int))) ∨ (cr15 = (0 : Int))) →
  (h35 : t4_0 = cr15) →
  (h36 : x0_c = t4_0) →
  (h37 : ((-9223372036854775808 : Int) ≤ x0_c) ∧ (x0_c ≤ (9223372036854775807 : Int))) →
  (h38 : x0_c ≤ (0 : Int)) →
  (h39 : t5_0 = (decide (x0_w = (1 : Int)))) →
  (h40 : (t5_0 = true) ∨ (t5_0 = false)) →
  (h41 : (t5_0 = true) → (t7_0 = (decide (x0_r = (1 : Int))))) →
  (h42 : (t5_0 = true) → (t6_0 = t7_0)) →
  (h43 : (t5_0 = false) → (t6_1 = false)) →
  (h44 : (t5_0 = true) → (t6_2 = t6_0)) →
  (h45 : (t5_0 = false) → (t6_2 = t6_1)) →
  (h46 : (t6_2 = true) ∨ (t6_2 = false)) →
  (h47 : (t6_2 = true) → (t9_0 = (decide (x0_c = (0 : Int))))) →
  (h48 : (t6_2 = true) → (t8_0 = t9_0)) →
  (h49 : (t6_2 = false) → (t8_1 = false)) →
  (h50 : (t6_2 = true) → (t8_2 = t8_0)) →
  (h51 : (t6_2 = false) → (t8_2 = t8_1)) →
  (h52 : t8_2 = true) →
  (1 : Int) < (Makoto.Seq.len x1_b) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ h12 _ _ _ _ _ _ _ _ h21 _ _ _ _ _ h27 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [returnedLength h12.1 h21 h27]
  decide

/-- main::main#s3.assert.1 -/
theorem argumentSize :
∀ (x0_data : List Int) (cr1 : Int) (cw1_0 : List Int) (w1 : List Int) (x1_data : List Int) (t0_0 : Int) (x0_n : Int),
  (h1 : x0_data = (List.replicate (4 : Nat) (0 : Int))) →
  (h2 : ((Makoto.Seq.len x0_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int)))))) →
  (h3 : ((-9223372036854775808 : Int) ≤ cr1) ∧ (cr1 ≤ (9223372036854775807 : Int))) →
  (h4 : ((0 : Int) ≤ (Makoto.Seq.len cw1_0)) ∧ (((Makoto.Seq.len cw1_0) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw1_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw1_0 w0)) ∧ ((Makoto.Seq.get cw1_0 w0) ≤ (255 : Int))))))) →
  (h5 : (Makoto.Seq.len cw1_0) = (Makoto.Seq.len x0_data)) →
  (h6 : (((-4095 : Int) ≤ cr1) ∧ (cr1 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr1) ∧ (cr1 ≤ (Makoto.Seq.len cw1_0)))) →
  (h7 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len w1)) → (((0 : Int) ≤ (Makoto.Seq.get w1 w0)) ∧ ((Makoto.Seq.get w1 w0) ≤ (255 : Int))))) →
  (h8 : (((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len cw1_0)) ∧ ((Makoto.Seq.len cw1_0) ≤ (Makoto.Seq.len x0_data)))) → ((Makoto.Seq.len w1) = ((Makoto.Seq.len cw1_0) - (0 : Int)))) →
  (h9 : (((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len cw1_0)) ∧ ((Makoto.Seq.len cw1_0) ≤ (Makoto.Seq.len x0_data)))) → (cw1_0 = (Makoto.V2.list_splice x0_data (0 : Int) (Makoto.Seq.len cw1_0) w1))) →
  (h10 : (¬(((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len cw1_0)) ∧ ((Makoto.Seq.len cw1_0) ≤ (Makoto.Seq.len x0_data))))) → ((cw1_0 = x0_data) ∧ (cr1 < (0 : Int)))) →
  (h11 : x1_data = cw1_0) →
  (h12 : t0_0 = cr1) →
  (h13 : x0_n = t0_0) →
  (h14 : ((-9223372036854775808 : Int) ≤ x0_n) ∧ (x0_n ≤ (9223372036854775807 : Int))) →
  x0_n ≤ (4 : Int) := by
  intro _ _ _ _ _ _ _
  intro _ h2 _ _ h5 h6 _ _ _ _ _ h12 h13 _
  rw [h5,h2.1] at h6
  exact (count (by decide) h6 h12 h13).2

/-- main::main#s10.assert.1 -/
theorem environmentSize :
∀ (x0_data : List Int) (cr1 : Int) (cw1_0 : List Int) (w1 : List Int) (x1_data : List Int) (t0_0 : Int) (x0_n : Int) (t1_0 : Bool) (cr8 : Int) (cw8_0 : List Int) (w8 : List Int) (x2_data : List Int) (t2_0 : Int) (x0_size : Int),
  (h1 : x0_data = (List.replicate (4 : Nat) (0 : Int))) →
  (h2 : ((Makoto.Seq.len x0_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int)))))) →
  (h3 : ((-9223372036854775808 : Int) ≤ cr1) ∧ (cr1 ≤ (9223372036854775807 : Int))) →
  (h4 : ((0 : Int) ≤ (Makoto.Seq.len cw1_0)) ∧ (((Makoto.Seq.len cw1_0) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw1_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw1_0 w0)) ∧ ((Makoto.Seq.get cw1_0 w0) ≤ (255 : Int))))))) →
  (h5 : (Makoto.Seq.len cw1_0) = (Makoto.Seq.len x0_data)) →
  (h6 : (((-4095 : Int) ≤ cr1) ∧ (cr1 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr1) ∧ (cr1 ≤ (Makoto.Seq.len cw1_0)))) →
  (h7 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len w1)) → (((0 : Int) ≤ (Makoto.Seq.get w1 w0)) ∧ ((Makoto.Seq.get w1 w0) ≤ (255 : Int))))) →
  (h8 : (((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len cw1_0)) ∧ ((Makoto.Seq.len cw1_0) ≤ (Makoto.Seq.len x0_data)))) → ((Makoto.Seq.len w1) = ((Makoto.Seq.len cw1_0) - (0 : Int)))) →
  (h9 : (((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len cw1_0)) ∧ ((Makoto.Seq.len cw1_0) ≤ (Makoto.Seq.len x0_data)))) → (cw1_0 = (Makoto.V2.list_splice x0_data (0 : Int) (Makoto.Seq.len cw1_0) w1))) →
  (h10 : (¬(((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len cw1_0)) ∧ ((Makoto.Seq.len cw1_0) ≤ (Makoto.Seq.len x0_data))))) → ((cw1_0 = x0_data) ∧ (cr1 < (0 : Int)))) →
  (h11 : x1_data = cw1_0) →
  (h12 : t0_0 = cr1) →
  (h13 : x0_n = t0_0) →
  (h14 : ((-9223372036854775808 : Int) ≤ x0_n) ∧ (x0_n ≤ (9223372036854775807 : Int))) →
  (h15 : x0_n ≤ (4 : Int)) →
  (h16 : t1_0 = (decide (x0_n ≠ (4 : Int)))) →
  (h17 : t1_0 = false) →
  (h18 : ((-9223372036854775808 : Int) ≤ cr8) ∧ (cr8 ≤ (9223372036854775807 : Int))) →
  (h19 : ((0 : Int) ≤ (Makoto.Seq.len cw8_0)) ∧ (((Makoto.Seq.len cw8_0) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw8_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw8_0 w0)) ∧ ((Makoto.Seq.get cw8_0 w0) ≤ (255 : Int))))))) →
  (h20 : (Makoto.Seq.len cw8_0) = (Makoto.Seq.len x1_data)) →
  (h21 : (((-4095 : Int) ≤ cr8) ∧ (cr8 ≤ (-1 : Int))) ∨ ((0 : Int) ≤ cr8)) →
  (h22 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len w8)) → (((0 : Int) ≤ (Makoto.Seq.get w8 w0)) ∧ ((Makoto.Seq.get w8 w0) ≤ (255 : Int))))) →
  (h23 : (((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len cw8_0)) ∧ ((Makoto.Seq.len cw8_0) ≤ (Makoto.Seq.len x1_data)))) → ((Makoto.Seq.len w8) = ((Makoto.Seq.len cw8_0) - (0 : Int)))) →
  (h24 : (((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len cw8_0)) ∧ ((Makoto.Seq.len cw8_0) ≤ (Makoto.Seq.len x1_data)))) → (cw8_0 = (Makoto.V2.list_splice x1_data (0 : Int) (Makoto.Seq.len cw8_0) w8))) →
  (h25 : (¬(((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len cw8_0)) ∧ ((Makoto.Seq.len cw8_0) ≤ (Makoto.Seq.len x1_data))))) → ((cw8_0 = x1_data) ∧ (cr8 < (0 : Int)))) →
  (h26 : x2_data = cw8_0) →
  (h27 : t2_0 = cr8) →
  (h28 : x0_size = t2_0) →
  (h29 : ((-9223372036854775808 : Int) ≤ x0_size) ∧ (x0_size ≤ (9223372036854775807 : Int))) →
  x0_size ≥ (-4095 : Int) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h21 _ _ _ _ _ h27 h28 _
  exact envLower h21 h27 h28

/-- main::main#s25.assert.1 -/
theorem sleepStatus :
∀ (x0_data : List Int) (cr1 : Int) (cw1_0 : List Int) (w1 : List Int) (x1_data : List Int) (t0_0 : Int) (x0_n : Int) (t1_0 : Bool) (cr8 : Int) (cw8_0 : List Int) (w8 : List Int) (x2_data : List Int) (t2_0 : Int) (x0_size : Int) (t3_0 : Bool) (cr16 : Int) (t4_0 : Int) (cr19 : Int) (t5_0 : Int) (x0_before : Int) (cr21 : Int) (t6_0 : Int) (x0_wait : Int) (cr23 : Int) (t7_0 : Int) (x0_after : Int),
  (h1 : x0_data = (List.replicate (4 : Nat) (0 : Int))) →
  (h2 : ((Makoto.Seq.len x0_data) = (4 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (4 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_data w0)) ∧ ((Makoto.Seq.get x0_data w0) ≤ (255 : Int)))))) →
  (h3 : ((-9223372036854775808 : Int) ≤ cr1) ∧ (cr1 ≤ (9223372036854775807 : Int))) →
  (h4 : ((0 : Int) ≤ (Makoto.Seq.len cw1_0)) ∧ (((Makoto.Seq.len cw1_0) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw1_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw1_0 w0)) ∧ ((Makoto.Seq.get cw1_0 w0) ≤ (255 : Int))))))) →
  (h5 : (Makoto.Seq.len cw1_0) = (Makoto.Seq.len x0_data)) →
  (h6 : (((-4095 : Int) ≤ cr1) ∧ (cr1 ≤ (-1 : Int))) ∨ (((0 : Int) ≤ cr1) ∧ (cr1 ≤ (Makoto.Seq.len cw1_0)))) →
  (h7 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len w1)) → (((0 : Int) ≤ (Makoto.Seq.get w1 w0)) ∧ ((Makoto.Seq.get w1 w0) ≤ (255 : Int))))) →
  (h8 : (((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len cw1_0)) ∧ ((Makoto.Seq.len cw1_0) ≤ (Makoto.Seq.len x0_data)))) → ((Makoto.Seq.len w1) = ((Makoto.Seq.len cw1_0) - (0 : Int)))) →
  (h9 : (((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len cw1_0)) ∧ ((Makoto.Seq.len cw1_0) ≤ (Makoto.Seq.len x0_data)))) → (cw1_0 = (Makoto.V2.list_splice x0_data (0 : Int) (Makoto.Seq.len cw1_0) w1))) →
  (h10 : (¬(((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len cw1_0)) ∧ ((Makoto.Seq.len cw1_0) ≤ (Makoto.Seq.len x0_data))))) → ((cw1_0 = x0_data) ∧ (cr1 < (0 : Int)))) →
  (h11 : x1_data = cw1_0) →
  (h12 : t0_0 = cr1) →
  (h13 : x0_n = t0_0) →
  (h14 : ((-9223372036854775808 : Int) ≤ x0_n) ∧ (x0_n ≤ (9223372036854775807 : Int))) →
  (h15 : x0_n ≤ (4 : Int)) →
  (h16 : t1_0 = (decide (x0_n ≠ (4 : Int)))) →
  (h17 : t1_0 = false) →
  (h18 : ((-9223372036854775808 : Int) ≤ cr8) ∧ (cr8 ≤ (9223372036854775807 : Int))) →
  (h19 : ((0 : Int) ≤ (Makoto.Seq.len cw8_0)) ∧ (((Makoto.Seq.len cw8_0) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw8_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw8_0 w0)) ∧ ((Makoto.Seq.get cw8_0 w0) ≤ (255 : Int))))))) →
  (h20 : (Makoto.Seq.len cw8_0) = (Makoto.Seq.len x1_data)) →
  (h21 : (((-4095 : Int) ≤ cr8) ∧ (cr8 ≤ (-1 : Int))) ∨ ((0 : Int) ≤ cr8)) →
  (h22 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len w8)) → (((0 : Int) ≤ (Makoto.Seq.get w8 w0)) ∧ ((Makoto.Seq.get w8 w0) ≤ (255 : Int))))) →
  (h23 : (((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len cw8_0)) ∧ ((Makoto.Seq.len cw8_0) ≤ (Makoto.Seq.len x1_data)))) → ((Makoto.Seq.len w8) = ((Makoto.Seq.len cw8_0) - (0 : Int)))) →
  (h24 : (((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len cw8_0)) ∧ ((Makoto.Seq.len cw8_0) ≤ (Makoto.Seq.len x1_data)))) → (cw8_0 = (Makoto.V2.list_splice x1_data (0 : Int) (Makoto.Seq.len cw8_0) w8))) →
  (h25 : (¬(((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (Makoto.Seq.len cw8_0)) ∧ ((Makoto.Seq.len cw8_0) ≤ (Makoto.Seq.len x1_data))))) → ((cw8_0 = x1_data) ∧ (cr8 < (0 : Int)))) →
  (h26 : x2_data = cw8_0) →
  (h27 : t2_0 = cr8) →
  (h28 : x0_size = t2_0) →
  (h29 : ((-9223372036854775808 : Int) ≤ x0_size) ∧ (x0_size ≤ (9223372036854775807 : Int))) →
  (h30 : x0_size ≥ (-4095 : Int)) →
  (h31 : t3_0 = (decide (x0_size ≠ (4 : Int)))) →
  (h32 : t3_0 = false) →
  (h33 : ((-9223372036854775808 : Int) ≤ cr16) ∧ (cr16 ≤ (9223372036854775807 : Int))) →
  (h34 : True) →
  (h35 : t4_0 = cr16) →
  (h36 : ((-9223372036854775808 : Int) ≤ cr19) ∧ (cr19 ≤ (9223372036854775807 : Int))) →
  (h37 : (((-4095 : Int) ≤ cr19) ∧ (cr19 ≤ (-1 : Int))) ∨ (cr19 ≥ (0 : Int))) →
  (h38 : t5_0 = cr19) →
  (h39 : x0_before = t5_0) →
  (h40 : ((-9223372036854775808 : Int) ≤ x0_before) ∧ (x0_before ≤ (9223372036854775807 : Int))) →
  (h41 : ((-9223372036854775808 : Int) ≤ cr21) ∧ (cr21 ≤ (9223372036854775807 : Int))) →
  (h42 : (((-4095 : Int) ≤ cr21) ∧ (cr21 ≤ (-1 : Int))) ∨ (cr21 = (0 : Int))) →
  (h43 : t6_0 = cr21) →
  (h44 : x0_wait = t6_0) →
  (h45 : ((-9223372036854775808 : Int) ≤ x0_wait) ∧ (x0_wait ≤ (9223372036854775807 : Int))) →
  (h46 : ((-9223372036854775808 : Int) ≤ cr23) ∧ (cr23 ≤ (9223372036854775807 : Int))) →
  (h47 : (((-4095 : Int) ≤ cr23) ∧ (cr23 ≤ (-1 : Int))) ∨ (cr23 ≥ (0 : Int))) →
  (h48 : t7_0 = cr23) →
  (h49 : x0_after = t7_0) →
  (h50 : ((-9223372036854775808 : Int) ≤ x0_after) ∧ (x0_after ≤ (9223372036854775807 : Int))) →
  x0_wait ≤ (0 : Int) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h42 h43 h44 _ _ _ _ _ _
  exact nonpositive h42 h43 h44

/-- main::@example1#d.example.1 -/
theorem byte37 :
((0 : Int) ≤ (37 : Int)) ∧ ((37 : Int) ≤ (255 : Int)) := by
  decide

/-- main::@example1#d.example.2 -/
theorem expected37 :
(true = true) ↔ ((37 : Int) = (37 : Int)) := by
  decide

/-- main::@example2#d.example.1 -/
theorem byte7 :
((0 : Int) ≤ (7 : Int)) ∧ ((7 : Int) ≤ (255 : Int)) := by
  decide

/-- main::@example2#d.example.2 -/
theorem unexpected7 :
¬((true = true) ↔ ((7 : Int) = (37 : Int))) := by
  decide

end Makoto.S1.Files.Released
