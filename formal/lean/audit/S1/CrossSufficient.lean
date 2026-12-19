import CrossAccess

/-! All rows, including the length postconditions, hold for every
valuation permitted by the preceding facts. Returned slice contents
are arbitrary. Only their recorded length and splice constrain the join. -/
namespace Makoto.S1.Cross
open Projection
set_option maxHeartbeats 1500000

variable {ρ : Env} {q : Shape} {b : Block} {n l v d a : Nat}

theorem restored_length (facts : Holds ρ (b.locals q))
    (out : Holds ρ (restored b.root (b.offset q.boxed))) :
    (ρ.lists (b.offset q.boxed+7)).length = (ρ.lists b.root).length := by
  obtain ⟨⟨⟨_,first⟩,_⟩,_⟩ :=
    (show ((_ ∧ _) ∧ _) ∧ _ from by
      simpa only [Block.locals,holds_append] using facts)
  obtain ⟨⟨_,lo⟩,_,ord,hi⟩ := bounds_iff.mp first
  simp only [restored,holds_cons,holds_nil,and_true] at out
  obtain ⟨_,_,len,reply⟩ := out
  rw [show ρ.lists (b.offset q.boxed+7) = _ from reply]
  exact splice_size lo.1 ord hi len

theorem Block.length (facts : Holds ρ (b.after q)) :
    (ρ.lists (b.last q.boxed)).length = (ρ.lists b.root).length := by
  unfold after at facts
  split at facts
  · rename_i grant
    obtain ⟨_,join⟩ := holds_append.mp facts
    obtain ⟨which,yes,no⟩ := join_iff.mp join
    change (ρ.lists (b.offset q.boxed + if q.boxed then 8 else 7)).length = _
    rw [if_pos grant]
    rcases which with left | right
    · obtain ⟨inner,eq⟩ := yes left
      obtain ⟨locals,out⟩ := holds_append.mp (holds_append.mp inner).2
      rw [eq]
      exact restored_length locals out
    · rw [no right]
  · rename_i grant
    obtain ⟨locals,out⟩ := holds_append.mp facts
    unfold last
    rw [if_neg grant]
    exact restored_length locals out

theorem branch_post (size : q.size = q.n)
    (facts : Holds ρ (branchStart q.n l ++ joinFacts (test 3 true) (test 3 false)
      ((branch q.n l).after q) (a+1) a 0)) (slot : (branch q.n l).last q.boxed = a) :
    (lengthEq (a+1) q.size).eval ρ 0 := by
  obtain ⟨pre,arms⟩ := holds_append.mp facts
  have len := (inputs_iff.mp (holds_append.mp pre).1).1.1
  obtain ⟨which,left,right⟩ := join_iff.mp arms
  rw [length_iff,size]
  rcases which with yes | no
  · obtain ⟨done,eq⟩ := left yes
    rw [eq,← slot]
    exact (Block.length done).trans len
  · rwa [right no]

theorem recur_post (size : q.size = q.n)
    (facts : Holds ρ (recStart q.n l ++ joinFacts (test 3 true) (test 3 false)
      (asNum 4 (dec 1 d) ++ (recur q.n l d).after q ++ resumed q a) (a+3) (a+2) 0)) :
    (lengthEq (a+3) q.size).eval ρ 0 := by
  obtain ⟨pre,arms⟩ := holds_append.mp facts
  have len := (inputs_iff.mp (holds_append.mp (holds_append.mp pre).1).1).1.1
  obtain ⟨which,left,right⟩ := join_iff.mp arms
  rw [length_iff,size]
  rcases which with yes | no
  · obtain ⟨done,eq⟩ := left yes
    have returned := (holds_append.mp done).2
    simp only [resumed,holds_cons,holds_nil,and_true,array_ok] at returned
    rw [eq,show ρ.lists (a+2) = ρ.lists (a+1) from returned.2.2.2]
    exact returned.1.1
  · rwa [right no]

theorem Shape.sufficient (bound : q.Bounded) (safe : q.Safe) : Valid q.goals := by
  obtain ⟨pos,src,first,gap,hi,size,limits⟩ := safe
  refine ArrayCall.valid_append.mpr ⟨(helper_iff bound).mpr ⟨pos,src⟩,?_⟩
  unfold caller
  cases f : q.form with
  | branch l =>
    rw [f] at limits
    refine ArrayCall.valid_append.mpr ⟨Block.sufficient bound ?_,
      valid_cons.mpr ⟨fun _ facts => branch_post size facts rfl,valid_nil⟩⟩
    intro τ facts
    obtain ⟨⟨⟨⟨len,_⟩,word,_⟩,cond⟩,yes⟩ := branch_iff.mp facts
    have lt := of_decide_eq_true (cond.symm.trans yes)
    exact ⟨len,word.1,first,gap,by change τ.ints 1 + q.gap < q.hi; omega,hi⟩
  | loop l v d =>
    rw [f] at limits
    obtain ⟨entry,space,rfl⟩ := limits
    simp only [ArrayCall.valid_append,valid_cons,valid_nil,and_true]
    refine ⟨⟨⟨?_,?_,?_,?_⟩,Block.sufficient bound ?_⟩,?_⟩
    · intro τ facts
      obtain ⟨⟨_,lim⟩,eq,_⟩ := init_iff.mp facts
      change τ.ints 3 ≤ ↑v
      omega
    · intro τ facts
      have h := loop_iff.mp (holds_append.mp facts).1
      change τ.ints 8 ≤ ↑v
      unfold LoopBody Cut at h
      omega
    · intro τ facts
      have h := loop_iff.mp (holds_append.mp (holds_append.mp facts).1).1
      change 0 ≤ τ.ints 5 ∧ τ.ints 8 < τ.ints 5
      unfold LoopBody Cut Word at h
      omega
    · intro τ facts
      obtain ⟨_,_,word,_,cond,yes⟩ := cut_iff.mp facts
      have gt := of_decide_eq_true (cond.symm.trans yes)
      apply (word_iff _ _ _).mpr
      change Word 64 (τ.ints 5 - ↑(1 : Nat))
      unfold Word at word ⊢
      omega
    · intro τ facts
      obtain ⟨⟨⟨_,src,_,lim,_⟩,eq,_⟩,same,w⟩ := loop_iff.mp facts
      exact ⟨src.1,w.1,first,gap,by change τ.ints 8 + q.gap < q.hi; omega,hi⟩
    · intro τ facts
      exact length_iff.mpr ((cut_iff.mp facts).2.1.1.trans size.symm)
  | recur l d =>
    rw [f] at limits
    obtain ⟨space,rfl⟩ := limits
    simp only [ArrayCall.valid_append,valid_cons,valid_nil,and_true]
    refine ⟨⟨?_,Block.sufficient bound ?_⟩,?_,?_,?_⟩
    · intro τ facts
      obtain ⟨⟨⟨⟨_,word,_⟩,_⟩,cond⟩,yes⟩ := rec_iff.mp facts
      have gt := of_decide_eq_true (cond.symm.trans yes)
      apply (word_iff _ _ _).mpr
      change Word 64 (τ.ints 1 - ↑(1 : Nat))
      unfold Word at word ⊢
      omega
    · intro τ facts
      obtain ⟨⟨⟨⟨input,lim⟩,_⟩,_⟩,eq,w⟩ := recur_iff.mp facts
      exact ⟨input.1.1,w.1,first,gap,by change τ.ints 4 + q.gap < q.hi; omega,hi⟩
    · intro τ facts
      have h := recur_iff.mp (holds_append.mp facts).1
      change τ.ints 4 ≤ ↑l
      unfold RecTest at h
      omega
    · intro τ facts
      have h := recur_iff.mp (holds_append.mp facts).1
      change 0 ≤ τ.ints 1 ∧ τ.ints 4 < τ.ints 1
      unfold RecTest Input Word at h
      omega
    · intro τ facts
      exact recur_post size facts

end Makoto.S1.Cross
