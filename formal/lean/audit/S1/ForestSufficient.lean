import ForestOuter

/-! Validity at each reached argument follows from the bounds at the
current counter. An iteration may start anywhere allowed by the cut,
including above the initial entry limit. -/
namespace Makoto.S1.Forest
open Projection

variable {q : Shape}

theorem Shape.sufficient (bound : q.Bounded) (safe : q.Safe) : Valid q.core := by
  obtain ⟨ok,fits⟩ := safe
  obtain ⟨small,_,_,_,ord⟩ := bound
  refine ArrayCall.valid_append.mpr ⟨Chain.helper_valid,?_⟩
  unfold Shape.caller
  cases form : q.form with
  | straight l =>
    rw [form] at fits
    apply Code.sufficient small ord
    intro ρ h
    have input := entry_iff.mp h
    have nonneg := input.2.1.1
    have le := input.2.2.2
    refine ⟨input.lengths,(ρ.ints q.sizes.length).toNat,by omega,fits _ ?_⟩
    change (ρ.ints q.sizes.length).toNat < l+1
    omega
  | loop l v =>
    rw [form] at ok fits
    change l ≤ v at ok
    simp only [ArrayCall.valid_append,valid_cons,valid_nil,and_true]
    generalize cuts q.sizes.length q.code = js
    refine ⟨⟨?_,?_,?_,?_⟩,Code.sufficient small ord ?_⟩
    · intro ρ h
      obtain ⟨⟨_,_,_,le⟩,eq,_⟩ := init_iff.mp h
      change ρ.ints (q.sizes.length+2) ≤ ↑v
      omega
    · intro ρ h
      have b := loop_iff.mp (holds_append.mp h).1
      change ρ.ints (countSlot q.sizes.length js+3) ≤ ↑v
      unfold LoopBody Cut at b
      omega
    · intro ρ h
      have b := loop_iff.mp (holds_append.mp (holds_append.mp h).1).1
      change 0 ≤ ρ.ints (countSlot q.sizes.length js) ∧
        ρ.ints (countSlot q.sizes.length js+3) < ρ.ints (countSlot q.sizes.length js)
      unfold LoopBody Cut Word at b
      omega
    · intro ρ h
      obtain ⟨_,_,word,_,guard,yes⟩ := cut_iff.mp h
      have := of_decide_eq_true (guard.symm.trans yes)
      apply (word_iff _ _ _).mpr
      change Word 64 (ρ.ints (countSlot q.sizes.length js) - 1)
      unfold Word at word ⊢
      omega
    · intro ρ h
      obtain ⟨⟨cut,eq,_⟩,same,word⟩ := loop_iff.mp h
      have le := cut.2.2.2.1
      have nonneg := word.1
      refine ⟨cut.lengths,(ρ.ints (countSlot q.sizes.length js+3)).toNat,by omega,fits _ ?_⟩
      change (ρ.ints (countSlot q.sizes.length js+3)).toNat < v
      omega
  | recur l =>
    rw [form] at fits
    simp only [ArrayCall.valid_append,valid_cons,valid_nil,and_true]
    refine ⟨⟨?_,Code.sufficient small ord ?_⟩,?_,?_⟩
    · intro ρ h
      obtain ⟨⟨_,word,_⟩,guard,yes⟩ := rec_iff.mp h
      have := of_decide_eq_true (guard.symm.trans yes)
      apply (word_iff _ _ _).mpr
      change Word 64 (ρ.ints q.sizes.length - 1)
      unfold Word at word ⊢
      omega
    · intro ρ h
      obtain ⟨⟨input,_⟩,eq,word⟩ := recur_iff.mp h
      have le := input.2.2.2
      have nonneg := word.1
      refine ⟨input.lengths,(ρ.ints (q.sizes.length+3)).toNat,by omega,fits _ ?_⟩
      change (ρ.ints (q.sizes.length+3)).toNat < l
      omega
    · intro ρ h
      obtain ⟨⟨⟨_,_,_,le⟩,_⟩,eq,_⟩ := recur_iff.mp (holds_append.mp h).1
      change ρ.ints (q.sizes.length+3) ≤ ↑l
      omega
    · intro ρ h
      obtain ⟨⟨⟨_,word,_⟩,_⟩,eq,_⟩ := recur_iff.mp (holds_append.mp h).1
      change 0 ≤ ρ.ints q.sizes.length ∧ ρ.ints (q.sizes.length+3) < ρ.ints q.sizes.length
      exact ⟨word.1,by omega⟩

end Makoto.S1.Forest
