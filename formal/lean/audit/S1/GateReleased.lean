import GateBounds
import GateRandom

/-! Exact original statements, with one-based hypothesis names. The driver
    recomputes both goal identities using the archived rules and domains. -/
namespace Makoto.S1.GateBounds
set_option autoImplicit false

theorem site6 :
∀ (x0_b : List Int) (x1_b : List Int) (cr2 : Int) (cw2_0 : List Int) (w2 : List Int) (x2_b : List Int) (t0_0 : Int) (x0_r : Int) (t1_0 : Bool),
  (h1 : x0_b = (List.replicate (1 : Nat) (0 : Int))) →
  (h2 : ((Makoto.Seq.len x0_b) = (1 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (1 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b w0)) ∧ ((Makoto.Seq.get x0_b w0) ≤ (255 : Int)))))) →
  (h3 : ((Makoto.Seq.len x1_b) = (1 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (1 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_b w0)) ∧ ((Makoto.Seq.get x1_b w0) ≤ (255 : Int)))))) →
  (h4 : true = true) →
  (h5 : ((-9223372036854775808 : Int) ≤ cr2) ∧ (cr2 ≤ (9223372036854775807 : Int))) →
  (h6 : ((0 : Int) ≤ (Makoto.Seq.len cw2_0)) ∧ (((Makoto.Seq.len cw2_0) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw2_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw2_0 w0)) ∧ ((Makoto.Seq.get cw2_0 w0) ≤ (255 : Int))))))) →
  (h7 : (Makoto.Seq.len cw2_0) = (Makoto.Seq.len x1_b)) →
  (h8 : (((-4095 : Int) ≤ cr2) ∧ (cr2 ≤ (-1 : Int))) ∨ (cr2 = (0 : Int))) →
  (h9 : ∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len w2)) → (((0 : Int) ≤ (Makoto.Seq.get w2 w0)) ∧ ((Makoto.Seq.get w2 w0) ≤ (255 : Int))))) →
  (h10 : (((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (1 : Int)) ∧ ((1 : Int) ≤ (Makoto.Seq.len x1_b)))) → ((Makoto.Seq.len w2) = ((1 : Int) - (0 : Int)))) →
  (h11 : (((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (1 : Int)) ∧ ((1 : Int) ≤ (Makoto.Seq.len x1_b)))) → (cw2_0 = (Makoto.V2.list_splice x1_b (0 : Int) (1 : Int) w2))) →
  (h12 : (¬(((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (1 : Int)) ∧ ((1 : Int) ≤ (Makoto.Seq.len x1_b))))) → ((cw2_0 = x1_b) ∧ (cr2 < (0 : Int)))) →
  (h13 : x2_b = cw2_0) →
  (h14 : t0_0 = cr2) →
  (h15 : x0_r = t0_0) →
  (h16 : ((-9223372036854775808 : Int) ≤ x0_r) ∧ (x0_r ≤ (9223372036854775807 : Int))) →
  (h17 : t1_0 = (decide (x0_r = (0 : Int)))) →
  (h18 : t1_0 = true) →
  (0 : Int) < (Makoto.Seq.len x2_b) := by
  intro _ x1 _ cw _ x2 _ _ _
  intro _ _ shape _ _ _ same _ _ _ _ _ moved
  intro _ _ _ _ _
  exact s6Kernel x1 cw x2 shape.1 same moved

theorem site13 :
∀ (x0_b : List Int) (x1_b : List Int) (cr2 : Int) (cw2_0 : List Int) (w2 : List Int) (x2_b : List Int) (t0_0 : Int) (x0_r : Int) (t1_0 : Bool) (t3_0 : Int) (t4_0 : Int) (cr8 : Bool) (t5_0 : Bool) (t2_0 : Bool) (t2_1 : Bool) (t2_2 : Bool) (ex1 : Int) (x3_b : List Int),
  (h1 : x0_b = (List.replicate (1 : Nat) (0 : Int))) →
  (h2 : ((Makoto.Seq.len x0_b) = (1 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (1 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x0_b w0)) ∧ ((Makoto.Seq.get x0_b w0) ≤ (255 : Int)))))) →
  (h3 : ((Makoto.Seq.len x1_b) = (1 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (1 : Int)) → (((0 : Int) ≤ (Makoto.Seq.get x1_b w0)) ∧ ((Makoto.Seq.get x1_b w0) ≤ (255 : Int)))))) →
  (h4 : (ex1 = (0 : Int)) ∨ (ex1 = (1 : Int))) →
  (h5 : (ex1 = (0 : Int)) → (true = false)) →
  (h6 : (ex1 = (1 : Int)) → (true = true)) →
  (h7 : (ex1 = (1 : Int)) → (((-9223372036854775808 : Int) ≤ cr2) ∧ (cr2 ≤ (9223372036854775807 : Int)))) →
  (h8 : (ex1 = (1 : Int)) → (((0 : Int) ≤ (Makoto.Seq.len cw2_0)) ∧ (((Makoto.Seq.len cw2_0) ≤ (18446744073709551615 : Int)) ∧ (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len cw2_0)) → (((0 : Int) ≤ (Makoto.Seq.get cw2_0 w0)) ∧ ((Makoto.Seq.get cw2_0 w0) ≤ (255 : Int)))))))) →
  (h9 : (ex1 = (1 : Int)) → ((Makoto.Seq.len cw2_0) = (Makoto.Seq.len x1_b))) →
  (h10 : (ex1 = (1 : Int)) → ((((-4095 : Int) ≤ cr2) ∧ (cr2 ≤ (-1 : Int))) ∨ (cr2 = (0 : Int)))) →
  (h11 : (ex1 = (1 : Int)) → (∀ w0 : Int, ((0 : Int) ≤ w0) → ((w0 < (Makoto.Seq.len w2)) → (((0 : Int) ≤ (Makoto.Seq.get w2 w0)) ∧ ((Makoto.Seq.get w2 w0) ≤ (255 : Int)))))) →
  (h12 : (ex1 = (1 : Int)) → ((((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (1 : Int)) ∧ ((1 : Int) ≤ (Makoto.Seq.len x1_b)))) → ((Makoto.Seq.len w2) = ((1 : Int) - (0 : Int))))) →
  (h13 : (ex1 = (1 : Int)) → ((((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (1 : Int)) ∧ ((1 : Int) ≤ (Makoto.Seq.len x1_b)))) → (cw2_0 = (Makoto.V2.list_splice x1_b (0 : Int) (1 : Int) w2)))) →
  (h14 : (ex1 = (1 : Int)) → ((¬(((0 : Int) ≤ (0 : Int)) ∧ (((0 : Int) ≤ (1 : Int)) ∧ ((1 : Int) ≤ (Makoto.Seq.len x1_b))))) → ((cw2_0 = x1_b) ∧ (cr2 < (0 : Int))))) →
  (h15 : (ex1 = (1 : Int)) → (x2_b = cw2_0)) →
  (h16 : (ex1 = (1 : Int)) → (t0_0 = cr2)) →
  (h17 : (ex1 = (1 : Int)) → (x0_r = t0_0)) →
  (h18 : (ex1 = (1 : Int)) → (((-9223372036854775808 : Int) ≤ x0_r) ∧ (x0_r ≤ (9223372036854775807 : Int)))) →
  (h19 : (ex1 = (1 : Int)) → (t1_0 = (decide (x0_r = (0 : Int))))) →
  (h20 : (ex1 = (1 : Int)) → ((t1_0 = true) ∨ (t1_0 = false))) →
  (h21 : (ex1 = (1 : Int)) → ((t1_0 = true) → (t3_0 = (0 : Int)))) →
  (h22 : (ex1 = (1 : Int)) → ((t1_0 = true) → (((0 : Int) ≤ t3_0) ∧ (t3_0 ≤ (18446744073709551615 : Int))))) →
  (h23 : (ex1 = (1 : Int)) → ((t1_0 = true) → (t3_0 < (Makoto.Seq.len x2_b)))) →
  (h24 : (ex1 = (1 : Int)) → ((t1_0 = true) → (t4_0 = (Makoto.Seq.get x2_b t3_0)))) →
  (h25 : (ex1 = (1 : Int)) → ((t1_0 = true) → (((0 : Int) ≤ t4_0) ∧ (t4_0 ≤ (255 : Int))))) →
  (h26 : (ex1 = (1 : Int)) → ((t1_0 = true) → ((cr8 = true) ↔ (t4_0 ≠ (0 : Int))))) →
  (h27 : (ex1 = (1 : Int)) → ((t1_0 = true) → (t5_0 = cr8))) →
  (h28 : (ex1 = (1 : Int)) → ((t1_0 = true) → (t2_0 = t5_0))) →
  (h29 : (ex1 = (1 : Int)) → ((t1_0 = false) → (t2_1 = false))) →
  (h30 : (ex1 = (1 : Int)) → ((t1_0 = true) → (t2_2 = t2_0))) →
  (h31 : (ex1 = (1 : Int)) → ((t1_0 = false) → (t2_2 = t2_1))) →
  (h32 : (ex1 = (1 : Int)) → (t2_2 = true)) →
  (h33 : (ex1 = (0 : Int)) → (x3_b = x1_b)) →
  (h34 : (ex1 = (1 : Int)) → (x3_b = x2_b)) →
  (0 : Int) < (Makoto.Seq.len x3_b) := by
  intro _ x1 _ cw _ x2 _ _ _ _ _ _ _ _ _ _ edge x3
  intro _ _ shape choice _ _ _ _ same _ _ _ _ _ moved
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ old written
  exact s13Kernel x1 cw x2 edge x3 shape.1 choice same moved old written

/-- The length used by the two proofs follows from an admitted host
    reply, with no premise on its status or the values it wrote. At the
    loop exit the caller still has to establish the selected edge. -/
theorem fromReply {X : Type} {obs : Host.Observe X} {inputs : X}
    {s : Host.State} {r : Host.Reply}
    (reply : Host.Admitted obs (GateRandom.request 1 inputs) s r)
    (size : Seq.len (GateRandom.integers s.buf) = 1) :
    let old := GateRandom.integers s.buf
    let current := GateRandom.integers (Host.applyReply (GateRandom.request 1 inputs) s r).buf
    0 < Seq.len current ∧
      ∀ (edge : Int) (out : List Int), edge = 0 ∨ edge = 1 →
        (edge = 0 → out = old) → (edge = 1 → out = current) → 0 < Seq.len out := by
  intro old current
  have same : Seq.len current = Seq.len old := (GateRandom.hostFacts reply).sameLength
  exact ⟨s6Kernel old current current size same rfl,
    fun edge out choice => s13Kernel old current current edge out size choice
      (fun _ => same) (fun _ => rfl)⟩

#print axioms site6
#print axioms site13
#print axioms fromReply
end Makoto.S1.GateBounds
