import MultiOuter

/-! Sufficiency uses arbitrary call replies. The joined versions have the
right lengths even if a nested block has no reached call. -/
namespace Makoto.S1.Multi
open Projection
open Cross (Vars Facts test lengthEq array less asNum dec rank)

variable {q : Shape}
set_option maxHeartbeats 1500000

theorem Shape.sufficient (safe : q.Safe) : Valid q.goals := by
  obtain ⟨p,t,fits,limits⟩ := safe
  unfold Shape.goals
  cases f : q.form with
  | branch l =>
    rw [f] at limits
    refine ArrayCall.valid_append.mpr ⟨Code.sufficient fits ?_,posts_iff.mpr ?_⟩
    · intro ρ h
      obtain ⟨⟨input,guard⟩,yes⟩ := branch_iff.mp h
      have := of_decide_eq_true (guard.symm.trans yes)
      exact ⟨input.lengths,by omega,by omega⟩
    · intro ρ h
      obtain ⟨pre,arms⟩ := holds_append.mp h
      have len := (inputs_iff.mp (holds_append.mp pre).1).lengths
      rw [p,t]
      exact join_lengths len (Code.lengths (s := branch) (c := q.code) (i := 2) len) arms
  | loop l v d =>
    rw [f] at limits
    obtain ⟨lim,left,right,rfl⟩ := limits
    simp only [ArrayCall.valid_append,posts_iff,valid_cons,valid_nil,and_true]
    refine ⟨⟨⟨?_,?_,?_,?_⟩,Code.sufficient fits ?_⟩,?_⟩
    · intro ρ h
      obtain ⟨⟨_,le⟩,eq,_⟩ := init_iff.mp h
      change ρ.ints 4 ≤ ↑v
      omega
    · intro ρ h
      have b := loop_iff.mp (holds_append.mp h).1
      change ρ.ints 10 ≤ ↑v
      unfold LoopBody Cut at b
      omega
    · intro ρ h
      have b := loop_iff.mp (holds_append.mp (holds_append.mp h).1).1
      change 0 ≤ ρ.ints 7 ∧ ρ.ints 10 < ρ.ints 7
      unfold LoopBody Cut Word at b
      omega
    · intro ρ h
      obtain ⟨_,_,_,word,_,guard,yes⟩ := cut_iff.mp h
      have := of_decide_eq_true (guard.symm.trans yes)
      apply (word_iff _ _ _).mpr
      change Word 64 (ρ.ints 7 - ↑(1 : Nat))
      unfold Word at word ⊢
      omega
    · intro ρ h
      obtain ⟨⟨⟨_,a,b,_,le,_⟩,eq,_⟩,same,_⟩ := loop_iff.mp h
      exact ⟨⟨a.1,b.1⟩,by omega,by omega⟩
    · intro ρ h
      obtain ⟨_,a,b,_⟩ := cut_iff.mp h
      rw [p,t]
      exact ⟨a.1,b.1⟩
  | recur l d =>
    rw [f] at limits
    obtain ⟨left,right,rfl⟩ := limits
    simp only [ArrayCall.valid_append,posts_iff,valid_cons,valid_nil,and_true]
    refine ⟨⟨⟨?_,Code.sufficient fits ?_⟩,?_,?_⟩,?_⟩
    · intro ρ h
      obtain ⟨⟨⟨⟨_,_,word,_⟩,_⟩,guard⟩,yes⟩ := rec_iff.mp h
      have := of_decide_eq_true (guard.symm.trans yes)
      apply (word_iff _ _ _).mpr
      change Word 64 (ρ.ints 2 - ↑(1 : Nat))
      unfold Word at word ⊢
      omega
    · intro ρ h
      obtain ⟨⟨⟨⟨input,le⟩,_⟩,_⟩,eq,_⟩ := recur_iff.mp h
      exact ⟨input.lengths,by omega,by omega⟩
    · intro ρ h
      have b := recur_iff.mp (holds_append.mp h).1
      change ρ.ints 5 ≤ ↑l
      unfold RecTest at b
      omega
    · intro ρ h
      have b := recur_iff.mp (holds_append.mp h).1
      change 0 ≤ ρ.ints 2 ∧ ρ.ints 5 < ρ.ints 2
      unfold RecTest Input Word at b
      omega
    · intro ρ h
      obtain ⟨pre,arms⟩ := holds_append.mp h
      have len := (inputs_iff.mp (holds_append.mp (holds_append.mp pre).1).1).lengths
      rw [p,t]
      exact join_lengths len (fun done => resumed_lengths (holds_append.mp done).2) arms

end Makoto.S1.Multi
