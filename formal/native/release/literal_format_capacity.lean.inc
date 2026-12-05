theorem roomFacts (c t b : W) (space : 6 ≤ c) (tag : t ≤ c-6) (body : b ≤ c-6-t) :
    t ≤ c ∧ t+1 ≤ c ∧ b ≤ c-(t+1) ∧ t+1+b ≤ c ∧ (t ≠ 0 → t-1 < c) ∧
    b+(t+1) < c ∧ b+(t+1)+1 < c ∧ b+(t+1)+2 < c ∧ b+(t+1)+3 < c ∧ b+(t+1)+4 < c := by
  have cap := c.isLt
  have sc : 6 ≤ c.toNat := space
  have tn : t.toNat ≤ c.toNat-6 := by
    have h : t.toNat ≤ (c-6).toNat := tag
    rwa [BitVec.toNat_sub_of_le space] at h
  have bn : b.toNat ≤ c.toNat-6-t.toNat := by
    have h : b.toNat ≤ (c-6-t).toNat := body
    rwa [BitVec.toNat_sub_of_le tag,BitVec.toNat_sub_of_le space] at h
  have cursor : (t+1).toNat = t.toNat+1 := BitVec.toNat_add_of_lt (by change t.toNat+1<2^64; omega)
  have off : t+1 ≤ c := by change (t+1).toNat ≤ c.toNat; rw [cursor]; omega
  have finish : (b+(t+1)).toNat = b.toNat + (t.toNat+1) := by
    rw [BitVec.toNat_add_of_lt (by rw [cursor];omega),cursor]
  have suffix (k : W) (hk : k.toNat ≤ 4) : b+(t+1)+k < c := by
    change (b+(t+1)+k).toNat < c.toNat
    rw [BitVec.toNat_add_of_lt (by rw [finish];omega),finish]
    omega
  refine ⟨?_,off,?_,?_,?_,?_,suffix 1 (by decide),suffix 2 (by decide),suffix 3 (by decide),suffix 4 (by decide)⟩
  · change t.toNat ≤ c.toNat; omega
  · change b.toNat ≤ (c-(t+1)).toNat; rw [BitVec.toNat_sub_of_le off,cursor]; omega
  · rw [BitVec.add_comm (t+1) b]; change (b+(t+1)).toNat ≤ c.toNat; rw [finish]; omega
  · intro pos
    have positive : t.toNat ≠ 0 := fun h => pos (BitVec.eq_of_toNat_eq h)
    have one : (1 : W) ≤ t := by change 1 ≤ t.toNat; omega
    change (t-1).toNat < c.toNat
    rw [BitVec.toNat_sub_of_le one]; omega
  · change (b+(t+1)).toNat < c.toNat; rw [finish]; omega

theorem canonical (x : W) (h : x ≤ 1) : x = 0 ∨ x = 1 := by
  change x.toNat ≤ 1 at h
  have m : x.toNat = 0 ∨ x.toNat = 1 := by omega
  exact m.elim (fun z => Or.inl (BitVec.eq_of_toNat_eq z)) (fun o => Or.inr (BitVec.eq_of_toNat_eq o))
theorem subZero (x y : W) : x-y=0 ↔ x=y := by grind
theorem armHI (x y : W) : (decide (x≥y) && (x-y != 0)) = decide (x>y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,ne_eq,subZero]
  constructor
  · rintro ⟨ge,nz⟩
    have different : x.toNat ≠ y.toNat := fun h => nz (BitVec.eq_of_toNat_eq h)
    change y.toNat ≤ x.toNat at ge
    change y.toNat < x.toNat
    omega
  · intro h; change y.toNat < x.toNat at h
    exact ⟨Nat.le_of_lt h,fun same => by subst y; omega⟩
