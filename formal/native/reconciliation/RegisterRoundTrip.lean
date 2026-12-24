import RegisterAccess
namespace NiuePay.RegisterSlice
set_option autoImplicit false

theorem slice_bit (r : Span) (x i : Nat) :
    (slice r x).testBit i = (decide (i < r.size) && x.testBit (i + r.lo)) := by
  rw [slice,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]

theorem round_trip (l : Layout) (h : l.valid) (x y : Nat)
    (small : x < 2^l.width) (fit : y < 2^l.size) :
    generatedRead l (generatedWrite l x y) = y := by
  have bits := (write l h x y small).2
  rw [(read l h _).1]
  unfold sailRead
  cases he : l.tail with
  | none =>
    simpa only [generatedWrite,he,get_eq h.1] using
      read_after_write h.1 small (show y < 2^l.head.size by
        simpa only [Layout.size,he,Option.map_none,Option.getD_none,Nat.add_zero] using fit)
  | some b =>
    obtain ⟨ok,sep,_,_⟩ := h.2 b he
    have lo := ok.1
    have hi := h.1.1
    change y < 2^(l.head.size + (l.tail.map Span.size).getD 0) at fit
    rw [he] at fit
    change y < 2^(l.head.size + b.size) at fit
    apply Nat.eq_of_testBit_eq
    intro i
    have hb : slice b (generatedWrite l x y) < 2^b.size := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [Nat.testBit_two_pow_mul_add _ hb]
    by_cases lt : i < b.size
    · have inB : b.lo ≤ i + b.lo ∧ i + b.lo ≤ b.hi := by unfold Span.size at lt; omega
      have outA : ¬ (l.head.lo ≤ i + b.lo ∧ i + b.lo ≤ l.head.hi) := by omega
      rw [if_pos lt,slice_bit,decide_eq_true lt,Bool.true_and,bits,sailBit,he]
      simp only [if_neg outA,inserted,if_pos inB,Nat.add_sub_cancel]
    · rw [if_neg lt,slice_bit]
      by_cases high : i - b.size < l.head.size
      · have inA : l.head.lo ≤ i - b.size + l.head.lo ∧
            i - b.size + l.head.lo ≤ l.head.hi := by unfold Span.size at high ⊢; omega
        rw [decide_eq_true high,Bool.true_and,bits,sailBit,he]
        simp only [if_pos inA,Nat.add_sub_cancel,Nat.add_sub_of_le (show b.size ≤ i by omega)]
      · rw [decide_eq_false high,Bool.false_and,high_zero fit (by omega)]

theorem shifted_fits (l : Layout) (h : l.valid) (b : Span) (he : l.tail = some b)
    (x : Nat) : b.size < 64 ∧ (get l.width l.head x <<< b.size) < 2^64 := by
  have bounds := (h.2 b he).2.2.1
  have pos : 1 ≤ l.head.size := by unfold Span.size; omega
  refine ⟨by omega,?_⟩
  rw [get_eq h.1, Nat.shiftLeft_eq]
  apply bound_change _ bounds
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)

#print axioms round_trip
#print axioms shifted_fits
end NiuePay.RegisterSlice
