import DataCallExtend

/-! Restoring unrelated functions preserves a resource refusal,
    including the exact stopping site and tick. The interpreter can
    signal a depth limit only after checking the target has a body. -/
namespace Makoto.S1.Raw.Full.Calls.Extend
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {q p : Program} {i : Nat} {f : Func} {b : Budget} {n site ticks : Nat}
    {s : State} {c : Config Window} {x : StmtKind} {dst : Option Nat}
    {args : List Arg} {ghosts : List Spec}

theorem reachLimit (ext : Agrees q p) (bad : reach q s dst i args ghosts = .error .limit) :
    reach p s dst i args ghosts = .error .limit := by
  have visible : q.fns[i]? = p.fns[i]? := by
    simp only [reach,bindError,mustError,mustOk,reduceCtorEq,and_false,false_or] at bad
    obtain ⟨g,_,bad⟩ := bad
    split at bad
    · exact absurd bad serveLimit
    split at bad
    · unfold emit at bad; split at bad <;> cases bad
    split at bad
    · simp only [receive,bindError,mustError,pureError,reduceCtorEq,and_false,exists_false,or_false] at bad
    obtain ⟨_,g,fn,sig⟩ := callLimit bad
    obtain ⟨code,body⟩ := hasBody sig
    rcases ext.slot i with same|⟨_,_,hidden⟩
    · exact same
    rw [hidden] at fn
    cases fn
    contradiction
  have same : call q s dst i args ghosts = call p s dst i args ghosts := by
    simp only [call,visible,elemsEq ext,lendEq ext]
  simp only [reach,visible,serveEq ext,same] at bad
  exact bad

theorem performLimit (ext : Agrees q p) (bad : perform q s x = .error .limit) :
    perform p s x = .error .limit := by
  simp only [perform,bindError,mustError,reqError,mustOk,reqOk,reduceCtorEq,and_false,false_or] at bad ⊢
  obtain ⟨g,atQ,u,quiet,bad⟩ := bad
  have lookup : ∃ h, p.fns[s.live.fid]? = some h := by
    rcases ext.slot s.live.fid with same|⟨h,atP,_⟩
    · exact ⟨g,same.symm.trans atQ⟩
    · exact ⟨h,atP⟩
  obtain ⟨h,atP⟩ := lookup
  refine ⟨h,atP,u,quiet,?_⟩
  split at bad
  · exact reachLimit ext bad
  · rename_i arg
    cases arg with
    | none => exact absurd bad answerLimit
    | some o =>
      simp only [bindError,mustError,reduceCtorEq,and_false,false_or] at bad
      obtain ⟨_,_,bad⟩ := bad
      exact absurd bad answerLimit
  · simp only [bindError,pureError,and_false,exists_false,or_false] at bad
    exact absurd bad insideLimit

theorem effectLimit (ext : Agrees q p)
    (bad : effectAt machine engine q f s c.live.stack = .error .limit) :
    effectAt machine engine p f s c.live.stack = .error .limit := by
  cases top : c.live.stack with
  | nil => rw [top] at bad; exact bad
  | cons head tail =>
    rw [top] at bad
    cases head with
    | loop l phase flag => cases phase <;> exact bad
    | block w =>
      simp only [effectAt] at bad ⊢
      cases found : machine.fetch w with
      | none => rw [found] at bad; contradiction
      | some pair =>
        obtain ⟨⟨k,site,sp⟩,next⟩ := pair
        rw [found] at bad
        exact performLimit (x := k) (s := s) ext bad

theorem executeLimit (ext : Agrees q p)
    (bad : drive machine engine q f b n c s = .rejected .limit site ticks) :
    drive machine engine p f b n c s = .rejected .limit site ticks := by
  induction n generalizing c s with
  | zero => exact bad
  | succ n ih =>
    rw [drive] at bad ⊢
    split at bad
    · rename_i full
      rw [if_pos full]
      exact bad
    rename_i free
    rw [if_neg free]
    cases eff : effectAt machine engine q f s c.live.stack with
    | error why =>
      rw [eff] at bad
      cases bad
      rw [effectLimit ext eff]
    | ok d =>
      obtain ⟨did,move⟩ := advanced (b := b) ext eff
      rw [eff] at bad
      rw [did]
      dsimp only at bad ⊢
      have shape : engine.shape q f = engine.shape p f := shapeEq ext
      have finish : engine.finish q f = engine.finish p f := finishEq ext
      rw [move,shape,finish] at bad
      split at bad
      · rename_i typed
        rw [if_pos typed]
        cases st : (step machine p b d.advice c).status <;> cases value : d.result <;>
          rw [st,value] at bad <;> try exact bad
        cases ran : drive machine engine q f b n (step machine p b d.advice c).state d.data with
        | success => rw [ran] at bad; contradiction
        | rejected why j k =>
          rw [ran] at bad
          cases bad
          rw [ih ran]
          rfl
      · rename_i wrong
        rw [if_neg wrong]
        exact bad

theorem enterLimit {vs : List Value} {input : Oracle} (ext : Agrees q p)
    (bad : Calls.enter q i vs b n input = .rejected .limit site ticks) :
    Calls.enter p i vs b n input = .rejected .limit site ticks := by
  unfold Calls.enter at bad ⊢
  split at bad
  · rename_i empty
    rw [if_pos empty]
    exact bad
  rename_i room
  rw [if_neg room]
  split at bad <;> try cases bad
  rename_i g z idx start
  have same : q.fns[i]? = p.fns[i]? := by
    rcases ext.slot i with same | ⟨g,_,masked⟩
    · exact same
    · simp [beginAt,masked] at start
  have first : beginAt machine p i = some z := by
    simpa only [beginAt,same] using start
  rw [same] at idx
  rw [prepareEq ext] at bad
  simp only [idx,first]
  split at bad <;> try cases bad
  exact executeLimit ext bad

#print axioms reachLimit
#print axioms performLimit
#print axioms executeLimit
#print axioms enterLimit
end Makoto.S1.Raw.Full.Calls.Extend
