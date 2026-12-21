import ChainGuards

/-! Validity for arbitrary reply slices and allocation choices.
Preserve all three lengths through every switch and outer join. -/
namespace Makoto.S1.Chain
open Projection
open Cross (Vars Facts test lengthEq array less asNum dec rank)

variable {q : Shape}
set_option maxHeartbeats 1500000

theorem Shape.sufficient (bound : q.Bounded) (safe : q.Safe) : Valid q.goals := by
  obtain ⟨p,t,r,fits,limits⟩ := safe
  refine ArrayCall.valid_append.mpr ⟨helper_valid,?_⟩
  have ord := bound.2.2.2.2.2
  unfold Shape.limit at fits
  unfold Shape.caller
  cases f : q.form with
  | branch l =>
    rw [f] at limits fits
    refine ArrayCall.valid_append.mpr ⟨emit_valid ord fits ?_,posts_iff.mpr ?_⟩
    · intro ρ h
      obtain ⟨⟨input,guard⟩,yes⟩ := branch_iff.mp h
      have := of_decide_eq_true (guard.symm.trans yes)
      exact ⟨input.lengths,this⟩
    · intro ρ h
      obtain ⟨pre,arms⟩ := holds_append.mp h
      have len := (inputs_iff.mp (holds_append.mp pre).1).lengths
      rw [p,t,r]
      exact joined_lengths len (trace_lengths (s := branch) (cs := q.calls) len) arms
  | loop l v d =>
    rw [f] at limits fits
    obtain ⟨lim,rfl⟩ := limits
    simp only [ArrayCall.valid_append,posts_iff,valid_cons,valid_nil,and_true]
    refine ⟨⟨⟨?_,?_,?_,?_⟩,emit_valid ord fits ?_⟩,?_⟩
    · intro ρ h
      obtain ⟨⟨_,le⟩,eq,_⟩ := init_iff.mp h
      change ρ.ints 5 ≤ ↑v
      omega
    · intro ρ h
      have b := loop_iff.mp (holds_append.mp h).1
      change ρ.ints 12 ≤ ↑v
      unfold LoopBody Cut at b
      omega
    · intro ρ h
      have b := loop_iff.mp (holds_append.mp (holds_append.mp h).1).1
      change 0 ≤ ρ.ints 9 ∧ ρ.ints 12 < ρ.ints 9
      unfold LoopBody Cut Word at b
      omega
    · intro ρ h
      obtain ⟨_,_,_,_,word,_,guard,yes⟩ := cut_iff.mp h
      have := of_decide_eq_true (guard.symm.trans yes)
      apply (word_iff _ _ _).mpr
      change Word 64 (ρ.ints 9 - ↑(1 : Nat))
      unfold Word at word ⊢
      omega
    · intro ρ h
      obtain ⟨⟨⟨_,a,b,c,_,le,_⟩,eq,_⟩,same,_⟩ := loop_iff.mp h
      exact ⟨lengths_iff.mpr ⟨a.1,b.1,c.1⟩,by change ρ.ints 12 < ↑v; omega⟩
    · intro ρ h
      obtain ⟨_,a,b,c,_⟩ := cut_iff.mp h
      rw [p,t,r]
      exact lengths_iff.mpr ⟨a.1,b.1,c.1⟩
  | recur l d =>
    rw [f] at limits fits
    have step : d = 1 := limits
    subst d
    simp only [ArrayCall.valid_append,posts_iff,valid_cons,valid_nil,and_true]
    refine ⟨⟨⟨?_,emit_valid ord fits ?_⟩,?_,?_⟩,?_⟩
    · intro ρ h
      obtain ⟨⟨⟨⟨_,_,_,word,_⟩,_⟩,guard⟩,yes⟩ := rec_iff.mp h
      have := of_decide_eq_true (guard.symm.trans yes)
      apply (word_iff _ _ _).mpr
      change Word 64 (ρ.ints 3 - ↑(1 : Nat))
      unfold Word at word ⊢
      omega
    · intro ρ h
      obtain ⟨⟨⟨⟨input,le⟩,_⟩,_⟩,eq,_⟩ := recur_iff.mp h
      exact ⟨input.lengths,by change ρ.ints 6 < ↑l; omega⟩
    · intro ρ h
      have b := recur_iff.mp (holds_append.mp h).1
      change ρ.ints 6 ≤ ↑l
      unfold RecTest at b
      omega
    · intro ρ h
      have b := recur_iff.mp (holds_append.mp h).1
      change 0 ≤ ρ.ints 3 ∧ ρ.ints 6 < ρ.ints 3
      unfold RecTest Input Word at b
      omega
    · intro ρ h
      obtain ⟨pre,arms⟩ := holds_append.mp h
      have len := (inputs_iff.mp (holds_append.mp (holds_append.mp pre).1).1).lengths
      rw [p,t,r]
      exact joined_lengths len (fun done => resumed_lengths (holds_append.mp done).2) arms

end Makoto.S1.Chain
