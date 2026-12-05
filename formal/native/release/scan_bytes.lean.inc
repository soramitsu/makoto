namespace ByteScan
inductive Scans (stop step : Nat) (read : Nat → UInt8) : Nat → Nat → Bool → Nat → Prop where
  | reject (p n) : read p ≠ 0 → Scans stop step read p (n+1) false stop
  | last (p) : read p = 0 → Scans stop step read p 1 true step
  | more (p n result cost) : read p = 0 → Scans stop step read (p+1) (n+1) result cost →
      Scans stop step read p (n+2) result (step+cost)

theorem scanned (stop step : Nat) (costs : stop ≤ step) (read : Nat → UInt8) (p n : Nat) :
    ∃ result cost, Scans stop step read p (n+1) result cost ∧ cost ≤ step*(n+1) ∧
      (result = true ↔ ∀ i, i < n+1 → read (p+i) = 0) := by
  induction n generalizing p with
  | zero =>
    by_cases h : read p = 0
    · exact ⟨true,step,.last p h,by simp,by simp [h]⟩
    · exact ⟨false,stop,.reject p 0 h,by simpa using costs,by simp [h]⟩
  | succ n ih =>
    by_cases h : read p = 0
    · obtain ⟨result,cost,ran,cap,all⟩ := ih (p+1)
      refine ⟨result,step+cost,.more p n result cost h ran,by rw [Nat.mul_succ]; omega, ?_⟩
      rw [all]
      constructor
      · intro tails i hi
        cases i with
        | zero => simpa using h
        | succ i => simpa only [Nat.add_assoc,Nat.add_comm 1 i] using tails i (by omega)
      · intro every i hi
        simpa only [Nat.add_assoc,Nat.add_comm 1 i] using every (i+1) (by omega)
    · refine ⟨false,stop,.reject p (n+1) h,by rw [Nat.mul_succ]; omega,?_⟩
      simp only [Bool.false_eq_true, false_iff]
      intro all
      exact h (by simpa using all 0 (by omega))

end ByteScan
