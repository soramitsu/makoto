import GridCuts

/-! The outer descent survives the entire inner loop. The inner descent
is independent of allocation and of the value loaded for the branch. -/
namespace Makoto.S1.Grid
open Projection

variable {q : Shape}

theorem Shape.control_valid (bound : q.Bounded) (safe : q.Safe) : Valid q.control := by
  obtain ⟨small,_,_,_,_,root,_⟩ := bound
  simp only [control,valid_cons,valid_nil,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro ρ h
    obtain ⟨⟨_,_,_,_,le,_⟩,eq,_⟩ := setup_iff.mp h
    have := safe.1
    change ρ.ints (q.sizes.length+3) ≤ ↑q.v
    omega
  · intro ρ h
    exact (outer_decrease (inner_start h)).1
  · intro ρ h
    exact (outer_decrease (inner_start (holds_append.mp h).1)).2.1
  · intro ρ h
    exact dec_word (holds_append.mp h).2
  · intro ρ h
    obtain ⟨_,_,pos⟩ := (outer_decrease h).2.2
    have ok := safe.2.1 (by omega)
    obtain ⟨prefix₀,last⟩ := holds_append.mp h
    have out := (holds_append.mp prefix₀).1
    have le := (setup_iff.mp (outside_setup out)).1.2.2.2.2.2
    have eq : ρ.ints (q.outerSlot+4) = ρ.ints (q.sizes.length+2) := (Cross.asNum_iff.mp last).1
    change ρ.ints (q.outerSlot+4) ≤ ↑q.w
    omega
  · intro ρ h
    exact (inner_decrease (holds_append.mp (holds_append.mp h).1).1).1
  · intro ρ h
    exact (inner_decrease (holds_append.mp (holds_append.mp (holds_append.mp h).1).1).1).2.1
  · intro ρ h
    exact dec_word (holds_append.mp h).2
  · intro ρ h
    obtain ⟨_,n,k,pt,idx,_⟩ := body_ready safe ρ h
    have tiny := Forest.array_size_bound small root
    apply (word_iff _ _ q.guardSum).mpr
    rw [guardSum,Index.eval_term _ pt]
    unfold Word
    omega
  · intro ρ h
    obtain ⟨body,sum⟩ := holds_append.mp h
    obtain ⟨lens,n,k,pt,idx,_⟩ := body_ready safe ρ body
    change ρ.ints (q.innerSlot+4) < (ρ.lists (q.startCursor.root q.root)).length
    rw [(Cross.asNum_iff.mp sum).1,guardSum,Index.eval_term _ pt,lens _ root]
    exact Int.ofNat_lt.mpr idx

theorem positive_guard {ρ : Env} (h : Holds ρ (q.arm true)) : 0 < q.threshold := by
  obtain ⟨prefix₀,selected⟩ := holds_append.mp h
  have read := (holds_append.mp (holds_append.mp prefix₀).2).2
  simp only [holds_cons,holds_nil,and_true,word_iff,Multi.guardFact,Cross.test,E.eval] at read selected
  obtain ⟨_,_,byte,test⟩ := read
  have lt := of_decide_eq_true (test.symm.trans selected)
  exact Int.ofNat_lt.mp (Int.lt_of_le_of_lt byte.1 lt)

theorem Shape.sufficient (bound : q.Bounded) (safe : q.Safe) : Valid q.core := by
  have v := control_valid bound safe
  obtain ⟨tiny,_,_,_,_,_,_,_,yes,no,_⟩ := bound
  refine ArrayCall.valid_append.mpr ⟨Chain.helper_valid,ArrayCall.valid_append.mpr
    ⟨v,ArrayCall.valid_append.mpr
      ⟨Call.rows_valid tiny yes ?_,Call.rows_valid tiny no ?_⟩⟩⟩
  · intro ρ h
    obtain ⟨lens,n,k,pt,_,fit,_⟩ := body_ready safe ρ (holds_append.mp (holds_append.mp h).1).1
    exact ⟨lens,n,k,pt,fit (positive_guard (q := q) h)⟩
  · intro ρ h
    obtain ⟨lens,n,k,pt,_,_,fit⟩ := body_ready safe ρ (holds_append.mp (holds_append.mp h).1).1
    exact ⟨lens,n,k,pt,fit⟩

end Makoto.S1.Grid
