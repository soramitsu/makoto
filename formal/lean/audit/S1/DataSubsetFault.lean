import DataCallExtend

/-! Restoring omitted bodies cannot change a reported budget cutoff or
    a source fault. The only excluded outcome is invalid. A call into
    a masked slot necessarily reports invalid before checking depth. -/
namespace Makoto.S1.Raw.Full.Calls.Extend
open Schema
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {q p : Program} {i : Nat} {f : Func} {b : Budget} {n : Nat}
  {s : State} {c : Config Window} {x : StmtKind}
  {dst : Option Nat} {args : List Arg} {ghosts : List Spec}
  {why : Fault} {site ticks : Nat}

theorem reachFault (ext : Agrees q p) (ordinary : why ≠ .invalid)
    (bad : reach q s dst i args ghosts = .error why) :
    reach p s dst i args ghosts = .error why := by
  rcases ext.slot i with same | ⟨g,_,atQ⟩
  · simp only [reach,serveEq ext,call,same,elemsEq ext,lendEq ext] at bad
    exact bad
  let hidden := {g with body := none, intrinsic := none}
  have op : opOf hidden = none := rfl
  have rd : readTarget hidden dst args ghosts = false := by
    simp [readTarget,byteDecl,hidden,opOf]
  have pr : output hidden dst args ghosts = none := by
    unfold output
    split
    · rfl
    · simp only [hidden,Option.bind_eq_bind]
      apply (show ∀ x : Option Unit, x.bind (fun _ => (none : Option Output)) = none from
        by intro x; cases x <;> rfl)
  have blocked : call q s dst i args ghosts = .error .invalid := by
    simp only [call,atQ,must,bind,Except.bind]
    rfl
  change q.fns[i]? = some hidden at atQ
  simp only [reach,atQ,must,bind,Except.bind,op,pr,rd,Bool.false_eq_true,ite_false,blocked] at bad
  cases bad
  contradiction

theorem performFault (ext : Agrees q p) (ordinary : why ≠ .invalid)
    (bad : perform q s x = .error why) :
    perform p s x = .error why := by
  simp only [perform,bindError,mustError,reqError,mustOk,reqOk,ordinary,
    and_false,false_or] at bad ⊢
  obtain ⟨g,atQ,u,quiet,did⟩ := bad
  have lookup : ∃ h, p.fns[s.live.fid]? = some h ∧
      ∀ k, inside g s.live.store k = inside h s.live.store k := by
    rcases ext.slot s.live.fid with same | ⟨h,atP,masked⟩
    · exact ⟨g,same.symm.trans atQ,fun _ => rfl⟩
    · rw [masked] at atQ
      cases atQ
      exact ⟨h,atP,localEq h _⟩
  obtain ⟨h,atP,same⟩ := lookup
  refine ⟨h,atP,u,quiet,?_⟩
  split at did
  · exact reachFault ext ordinary did
  · simp only [answerEq ext] at did
    exact did
  · simp only [same] at did
    exact did

theorem effectFault (ext : Agrees q p) (ordinary : why ≠ .invalid)
    (bad : effectAt machine engine q f s c.live.stack = .error why) :
    effectAt machine engine p f s c.live.stack = .error why := by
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
        rw [found] at bad
        exact performFault ext ordinary bad

theorem executeFault (ext : Agrees q p) (ordinary : why ≠ .invalid)
    (bad : drive machine engine q f b n c s = .rejected why site ticks) :
    drive machine engine p f b n c s = .rejected why site ticks := by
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
    | error e =>
      rw [eff] at bad
      cases bad
      rw [effectFault ext ordinary eff]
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
        | rejected e j k =>
          rw [ran] at bad
          cases bad
          rw [ih ran]
          rfl
      · rename_i untyped
        rw [if_neg untyped]
        exact bad

theorem enterFault (ext : Agrees q p) {vs : List Value} {stream : Oracle}
    (ordinary : why ≠ .invalid)
    (bad : Calls.enter q i vs b n stream = .rejected why site ticks) :
    Calls.enter p i vs b n stream = .rejected why site ticks := by
  unfold Calls.enter at bad ⊢
  split at bad
  · rename_i depth
    rw [if_pos depth]
    exact bad
  rename_i depth
  rw [if_neg depth]
  split at bad
  · rename_i g z idx start
    have same : q.fns[i]? = p.fns[i]? := by
      rcases ext.slot i with same | ⟨h,_,masked⟩
      · exact same
      · simp [beginAt,masked] at start
    have first : beginAt machine p i = some z := by
      simpa only [beginAt,same] using start
    rw [same] at idx
    rw [prepareEq ext] at bad
    simp only [idx,first]
    split at bad
    · exact executeFault ext ordinary bad
    · cases bad; contradiction
  · cases bad; contradiction

#print axioms enterFault
end Makoto.S1.Raw.Full.Calls.Extend
