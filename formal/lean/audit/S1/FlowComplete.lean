import FlowShape

/-! Each emitted goal follows from its arithmetic obligation. The two
versions joined at the end of the conditional are related to their sources
only under the corresponding branch guard. No arbitrary value assigned to
a variable of an untaken branch is used. -/
namespace Makoto.S1.Bridge

open Sites

variable {c : Config} {ρ : Env}

private theorem splitFacts {xs ys : List Term} (facts : Holds (xs ++ ys) ρ) :
    Holds xs ρ ∧ Holds ys ρ :=
  ⟨fun _ mem => facts _ (List.mem_append_left _ mem),
   fun _ mem => facts _ (List.mem_append_right _ mem)⟩

private theorem previousFacts (facts : Holds (start c) ρ) :
    wf (ρ 0) ∧ ρ 0 > c.minInput := by
  simpa [Holds,start,Emit.word,Term.holds,Term.val,wf] using facts

private theorem countFacts (facts : Holds (headFacts c) ρ) :
    wf (ρ 2) ∧ ρ 2 ≤ c.bound ∧ ρ 3 = (if ρ 2 > c.stop then 1 else 0) := by
  have tail := (splitFacts facts).2
  simpa [Holds,Emit.word,Term.holds,Term.val,wf] using tail

private theorem insideFacts (facts : Holds (loopBody c) ρ) :
    wf (ρ 2) ∧ ρ 2 ≤ c.bound ∧ ρ 2 > c.stop ∧ ρ 4 = (if ρ 2 > c.threshold then 1 else 0) := by
  obtain ⟨head,tail⟩ := splitFacts facts
  obtain ⟨bounded,le,test⟩ := countFacts head
  simp [Holds,Term.holds,Term.val] at tail
  exact ⟨bounded,le,by rw [tail.1] at test; split at test <;> omega,tail.2⟩

private theorem actualValue : (input c).val ρ = c.arg (ρ 2) := by
  cases h : c.argument <;> simp [input,h,Term.val,Config.arg]

private theorem joinedFacts (h : Obligations c) (facts : Holds (merged c) ρ) :
    ρ 9 ≤ c.bound ∧ 0 ≤ ρ 2 ∧ ρ 9 < ρ 2 := by
  obtain ⟨body,guarded⟩ := splitFacts facts
  obtain ⟨bounded,le,active,test⟩ := insideFacts body
  simp [Holds,Term.holds,Term.val,yes,no,Emit.word,actualValue] at guarded
  obtain ⟨_,word,callee,assign,copy,_,reset,_,left,right⟩ := guarded
  by_cases taken : ρ 2 > c.threshold
  · rw [if_pos taken] at test
    have out := h.taken _ _ bounded le active taken (word test) (callee test)
    rw [left test,copy test,assign test]
    exact ⟨out.1,bounded.1,out.2⟩
  · rw [if_neg taken] at test
    have out := h.other _ bounded le active taken
    rw [right test,reset test]
    exact ⟨out.1,bounded.1,out.2⟩

theorem complete (h : Obligations c) : Valid (emitted c) := by
  unfold emitted
  refine valid_cons ?_ (valid_cons ?_ (valid_cons ?_ (valid_cons ?_
    (valid_cons ?_ (valid_cons ?_ (valid_cons ?_ (by simp [Valid])))))))
  · intro env _ facts
    obtain ⟨wx,lo⟩ := previousFacts facts
    simpa [Term.holds,Term.val,Emit.word,minus,wf] using h.overflow _ wx lo
  · intro env _ facts
    obtain ⟨prior,tail⟩ := splitFacts facts
    obtain ⟨wx,lo⟩ := previousFacts prior
    simp [Holds,Term.holds,Term.val,Emit.word,minus] at tail
    simp [Term.holds,Term.val]
    rw [tail.1]
    exact h.callee _ wx lo (tail.1 ▸ tail.2)
  · intro env _ facts
    change Holds (seed c) env at facts
    simp [Holds,seed,Term.holds,Term.val,Emit.word] at facts
    simp [Term.holds,Term.val]
    rw [facts.2.2.1]
    exact h.entry _ facts.1 facts.2.1
  · intro env _ facts
    simpa [kept,Term.holds,Term.val] using (joinedFacts h facts).1
  · intro env _ facts
    simpa [Term.holds,Term.val] using (joinedFacts h (splitFacts facts).1).2
  · intro env _ facts
    obtain ⟨body,tail⟩ := splitFacts facts
    obtain ⟨bounded,le,active,test⟩ := insideFacts body
    simp [Holds,yes,Term.holds,Term.val] at tail
    rw [tail] at test
    have taken : env 2 > c.threshold := by split at test <;> omega
    simpa [Term.holds,Term.val,actualValue] using h.call _ bounded le active taken
  · intro env _ facts
    obtain ⟨head,tail⟩ := splitFacts facts
    obtain ⟨bounded,le,test⟩ := countFacts head
    simp [Holds,Term.holds,Term.val] at tail
    rw [tail] at test
    have done : ¬ env 2 > c.stop := by split at test <;> omega
    simpa [Term.holds,Term.val] using h.exit _ bounded le done

end Makoto.S1.Bridge
