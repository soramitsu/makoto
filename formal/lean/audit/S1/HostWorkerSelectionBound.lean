/-! A finite range of indices, each selected at most a fixed number of
    times, bounds the length of the non-parent part of a trace. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
set_option autoImplicit false

theorem countLimit (n b : Nat) (ys : List Nat)
    (zero : ys.count 0 = 0) (future : ∀ i, 2+n ≤ i → ys.count i = 0)
    (paid : ∀ i, 2 ≤ i → i < 2+n → ys.count i ≤ b) :
    ys.length ≤ ys.count 1 + n*b := by
  induction n generalizing ys with
  | zero =>
    have eq : ys.count 1 = ys.length := by
      rw [List.count_eq_length]
      intro i atRow
      have pos := List.count_pos_iff.mpr atRow
      by_cases high : 2 ≤ i
      · have := future i high
        omega
      by_cases low : i = 0
      · subst i
        omega
      omega
    simp [eq]
  | succ n ih =>
    let j := 2+n
    let zs := ys.filter (· != j)
    have same (i : Nat) (ne : i ≠ j) : zs.count i = ys.count i :=
      List.count_filter (p := fun k => k != j) (by simp [ne])
    have none : zs.count j = 0 := by simp [zs,List.count_eq_zero]
    have rest : zs.length ≤ zs.count 1 + n*b := by
      apply ih
      · rw [same 0 (by unfold j; omega),zero]
      · intro i high
        by_cases eq : i = j
        · rw [eq,none]
        rw [same i eq,future i (by unfold j at eq; omega)]
      · intro i low high
        rw [same i (by unfold j; omega)]
        exact paid i low (by omega)
    have part : ys.length = ys.count j + zs.length := by
      simpa [zs,List.count_eq_length_filter,List.countP_eq_length_filter,bne] using
        (List.length_eq_countP_add_countP (· == j) (l := ys))
    have cap := paid j (by unfold j; omega) (by unfold j; omega)
    rw [same 1 (by unfold j; omega)] at rest
    rw [Nat.succ_mul]
    omega

#print axioms countLimit

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
