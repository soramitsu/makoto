import Rules

namespace Makoto.S1

variable {S V : Type} {p : Program S V}

private theorem terminates_body (goals : AllGoals p) (caller : Nat × S)
    (total : (p.lookup caller.1).total = true)
    (calls : ∀ target, p.order.less target caller → (p.lookup target.1).total = true →
      (p.lookup target.1).pre target.2 → Terminates p (p.lookup target.1).body target.2)
    {c : Code S V} {Q : Post S V} {s : S} (w : wp p caller c Q s) :
    Terminates p c s := by
  induction c generalizing s Q with
  | skip => exact .skip
  | act op =>
    obtain ⟨t,h⟩ := (op.valid s w.1).1
    exact .act ⟨.ok t,h⟩
  | check => exact .check
  | abort => exact .abort
  | ret => exact .ret
  | brk => exact .brk
  | cont => exact .cont
  | seq a b left right =>
    rw [wp] at w
    exact .seq (left w) fun _ _ run => right (Q := Q) (run_safe goals run _ _ w).2
  | branch test a b yes no =>
    cases cond : test s with
    | true => exact .yes cond (yes (w.1 cond))
    | false => exact .no cond (no (w.2 cond))
  | loop inv ord round body =>
    induction s using ord.wf.induction with
    | h u earlier =>
      have r := w.2 u w.1
      refine .loop (body r) ?_
      intro t x g run again
      have backEdge := back_ok again (run_safe goals run _ _ r).2
      exact earlier t (backEdge.2 total) ⟨backEdge.1,w.2⟩
  | call id enter resume =>
    have decreases := w.2.1 total
    exact .call (calls (id, enter s) decreases.2 decreases.1 w.1)

theorem terminates (goals : AllGoals p) (entry : Nat × S) :
    (p.lookup entry.1).total = true → (p.lookup entry.1).pre entry.2 →
    Terminates p (p.lookup entry.1).body entry.2 := by
  induction entry using p.order.wf.induction with
  | h e ih =>
    intro total pre
    exact terminates_body goals e total ih (goals e.1 e.2 pre)

/-- A termination tree cannot witness an execution stuck without a result. -/
theorem Terminates.completes {c : Code S V} {s : S} (term : Terminates p c s) :
    ∃ t x g, Run p c s t x g ∧ x ≠ .cut := by
  induction term with
  | skip => exact ⟨_,_,_,.skip,by simp⟩
  | act enabled =>
    obtain ⟨r,h⟩ := enabled
    cases r with
    | ok => exact ⟨_,_,_,.act h,by simp⟩
    | error => exact ⟨_,_,_,.error h,by simp⟩
  | check => exact ⟨_,_,_,.check,by simp⟩
  | abort => exact ⟨_,_,_,.abort,by simp⟩
  | ret => exact ⟨_,_,_,.ret,by simp⟩
  | brk => exact ⟨_,_,_,.brk,by simp⟩
  | cont => exact ⟨_,_,_,.cont,by simp⟩
  | seq _ _ left right =>
    obtain ⟨t,x,g,r,complete⟩ := left
    by_cases h : x = .next
    · subst x
      obtain ⟨u,y,k,rest,done⟩ := right t g r
      exact ⟨_,_,_,.seq r rest,done⟩
    · exact ⟨_,_,_,.stop r h,complete⟩
  | yes cond _ arm =>
    obtain ⟨_,_,_,r,h⟩ := arm
    exact ⟨_,_,_,.yes cond r,h⟩
  | no cond _ arm =>
    obtain ⟨_,_,_,r,h⟩ := arm
    exact ⟨_,_,_,.no cond r,h⟩
  | loop _ _ round rest =>
    obtain ⟨t,x,g,r,complete⟩ := round
    cases h : back x with
    | true =>
      obtain ⟨_,_,_,tail,done⟩ := rest t x g r h
      exact ⟨_,_,_,.repeatRound r h tail,done⟩
    | false =>
      refine ⟨_,_,_,.leave r h,?_⟩
      cases x <;> simp_all [unwind] <;> split <;> simp_all
  | @call s id enter resume _ child =>
    obtain ⟨t,x,g,r,complete⟩ := child
    by_cases h : ∃ v, x = .ret v
    · obtain ⟨v,rfl⟩ := h
      exact ⟨_,_,_,.call r,by simp⟩
    · exact ⟨_,_,_,.propagate r (by simpa using h),by cases x <;> simp_all [escape]⟩

structure Correct (p : Program S V) : Prop where
  safe : ∀ id s, (p.lookup id).pre s →
    ∀ t x g, Run p (p.lookup id).body s t x g →
      g ∧ (x = .cut ∨ ∃ v, x = .ret v ∧ (p.lookup id).post s t v)
  total : ∀ id s, (p.lookup id).pre s → (p.lookup id).total = true →
    Terminates p (p.lookup id).body s ∧
    ∃ t v g, Run p (p.lookup id).body s t (.ret v) g ∧ g ∧ (p.lookup id).post s t v

/-- All inputs to every declared function, independently of entry reachability. -/
theorem sound (goals : AllGoals p) : Correct p := by
  constructor
  · intro id s pre t x g r
    obtain ⟨checked,post⟩ := run_safe goals r _ _ (goals id s pre)
    exact ⟨checked,by cases x <;> simp_all [accepts,returns]⟩
  · intro id s pre total
    have tree := terminates goals (id,s) total pre
    refine ⟨tree,?_⟩
    obtain ⟨t,x,g,r,done⟩ := tree.completes
    obtain ⟨checked,post⟩ := run_safe goals r _ _ (goals id s pre)
    cases x <;> simp [accepts,returns] at post
    · exact ⟨_,_,_,r,checked,post⟩
    · contradiction

end Makoto.S1
