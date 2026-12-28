import DataCallExtend

/-! Extending a masked program preserves resource exhaustion, including
    its site and tick count. The only effect-level depth refusal has a
    declared target with a body. An erased slot cannot be that target. -/
namespace Makoto.S1.Raw.Full.Calls.Extend
open Schema
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {p q : Schema.Program} {s : State} {f : Func} {c : Config Window}
  {b : Budget} {i n site ticks : Nat} {dst : Option Nat} {args : List Arg} {ghosts : List Spec}

theorem reachLimit (ext : Agrees q p) (bad : reach q s dst i args ghosts = .error .limit) :
    reach p s dst i args ghosts = .error .limit := by
  have same : q.fns[i]? = p.fns[i]? := by
    rcases ext.slot i with same | ⟨g,_,atQ⟩
    · exact same
    simp only [reach,bindError,mustError,mustOk,reduceCtorEq,and_false,false_or] at bad
    obtain ⟨_,_,bad⟩ := bad
    split at bad
    · exact absurd bad serveLimit
    split at bad
    · unfold emit at bad; split at bad <;> cases bad
    split at bad
    · simp only [receive,bindError,mustError,pureError,reduceCtorEq,and_false,exists_false,or_false] at bad
    obtain ⟨_,h,idx,sig⟩ := callLimit bad
    obtain ⟨code,body⟩ := hasBody sig
    rw [atQ] at idx
    cases idx
    contradiction
  simp only [reach,call,same,serveEq ext,elemsEq ext,lendEq ext] at bad
  exact bad

theorem performLimit (ext : Agrees q p) {k : StmtKind}
    (bad : perform q s k = .error .limit) : perform p s k = .error .limit := by
  simp only [perform,bindError,mustError,reqError,mustOk,reqOk,reduceCtorEq,
    and_false,false_or] at bad ⊢
  obtain ⟨g,atQ,u,quiet,failed⟩ := bad
  have lookup : ∃ h, p.fns[s.live.fid]? = some h ∧
      ∀ j, inside g s.live.store j = inside h s.live.store j := by
    rcases ext.slot s.live.fid with same | ⟨h,atP,masked⟩
    · exact ⟨g,same.symm.trans atQ,fun _ => rfl⟩
    · rw [masked] at atQ
      cases atQ
      exact ⟨h,atP,localEq _ _⟩
  obtain ⟨h,atP,same⟩ := lookup
  refine ⟨h,atP,u,quiet,?_⟩
  split at failed
  · exact reachLimit ext failed
  · simp only [answerEq ext] at failed
    exact failed
  · simp only [same] at failed
    exact failed

theorem exhausted (ext : Agrees q p) {stack : Spine Window}
    (bad : effectAt machine engine q f s stack = .error .limit) :
    effectAt machine engine p f s stack = .error .limit := by
  cases stack with
  | nil => exact bad
  | cons head tail =>
    cases head with
    | loop l phase flag => cases phase <;> exact bad
    | block w =>
      simp only [effectAt] at bad ⊢
      cases found : machine.fetch w with
      | none => rw [found] at bad; contradiction
      | some pair =>
        rw [found] at bad
        exact performLimit ext bad

theorem executeLimit (ext : Agrees q p)
    (bad : drive machine engine q f b n c s = .rejected .limit site ticks) :
    drive machine engine p f b n c s = .rejected .limit site ticks := by
  induction n generalizing c s with
  | zero => exact bad
  | succ n ih =>
    rw [drive] at bad ⊢
    by_cases spent : Raw.Full.spent machine b c
    · rw [if_pos spent] at bad ⊢
      exact bad
    rw [if_neg spent] at bad ⊢
    cases eff : effectAt machine engine q f s c.live.stack with
    | error e =>
      rw [eff] at bad
      have eq : e = .limit := by injection bad
      subst e
      rw [exhausted ext eff]
      exact bad
    | ok d =>
      obtain ⟨did,move⟩ := advanced (b := b) ext eff
      rw [eff] at bad
      rw [did]
      dsimp only at bad ⊢
      have shape : engine.shape q f = engine.shape p f := shapeEq ext
      have finish : engine.finish q f = engine.finish p f := finishEq ext
      rw [move,shape,finish] at bad
      by_cases off : ¬engine.shape p f d.data = true
      · rw [if_neg off] at bad ⊢; exact bad
      rw [if_pos (Classical.byContradiction off)] at bad ⊢
      cases st : (step machine p b d.advice c).status <;> cases value : d.result <;>
        rw [st,value] at bad <;> try exact bad
      cases ran : drive machine engine q f b n (step machine p b d.advice c).state d.data with
      | success => rw [ran] at bad; contradiction
      | rejected e j t =>
        rw [ran] at bad
        change Outcome.rejected e j t = (Outcome.rejected .limit site ticks : Result) at bad
        cases bad
        rw [ih ran]
        rfl

theorem enterLimit (ext : Agrees q p) {vs : List Value} {stream : Oracle}
    (bad : Calls.enter q i vs b n stream = .rejected .limit site ticks) :
    Calls.enter p i vs b n stream = .rejected .limit site ticks := by
  by_cases depth : b.depth = 0
  · simp only [Calls.enter,depth,ite_true] at bad ⊢
    exact bad
  simp only [Calls.enter,depth,ite_false] at bad ⊢
  have same : q.fns[i]? = p.fns[i]? := by
    rcases ext.slot i with same | ⟨g,_,masked⟩
    · exact same
    · simp only [beginAt,masked,Option.bind_eq_bind,Option.bind_some,Option.bind_none] at bad
      cases bad
  simp only [beginAt,same,prepareEq ext] at bad ⊢
  split at bad <;> try exact bad
  split at bad <;> try exact bad
  exact executeLimit ext bad

end Makoto.S1.Raw.Full.Calls.Extend
