have branch (x : BitVec 64) : (x >>> 14 != 0) = decide ((128 : BitVec 64) ≤ x >>> 7) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_eq, BitVec.le_def]
  rw [show (x >>> 14 ≠ 0) ↔ _ from not_congr BitVec.toNat_eq]
  change ¬x.toNat >>> 14 = 0 ↔ 128 ≤ x.toNat >>> 7
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  omega
refine ⟨by decide +kernel, ?_, ?_⟩
· funext r
  change ((if ((r @value >>> 14) != 0) then _ else _), _) = ((if (128 : BitVec 64) ≤ r @value >>> 7 then _ else _), _)
  rw [branch]
  simp only [decide_eq_true_eq]
  rfl
· apply Subrelation.wf (r := fun next prev : Nat → BitVec 64 => (next @value).toNat < (prev @value).toNat) _ (measure (fun r : Nat → BitVec 64 => (r @value).toNat)).wf
  intro next prev step
  change ((if ((prev @value >>> 14) != 0) then _ else _), _) = (_, next) at step
  rw [branch] at step
  simp only [decide_eq_true_eq, Prod.mk.injEq] at step
  rcases step with ⟨goes, rfl⟩
  split at goes
  · rename_i h
    change 128 ≤ (prev @value).toNat >>> 7 at h
    change (prev @value).toNat >>> 7 < (prev @value).toNat
    rw [Nat.shiftRight_eq_div_pow] at h ⊢
    omega
  · exact False.elim ((by decide +kernel : _ ≠ _) goes)
