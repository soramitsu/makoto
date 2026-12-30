import DataCallExtend

/-! A hidden function can introduce an invalid dispatch. Every other
    rejection of the retained program transfers with the exact fault,
    source location and consumed ticks, at the original budget. -/
namespace Makoto.S1.Raw.Full.Calls.Extend
open Schema
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6800000

variable {q p : Program} {i : Nat} {f : Func} {b : Budget} {n : Nat}
    {s : State} {c : Config Window} {x : StmtKind} {e : Fault} {site ticks : Nat}

theorem rejectedCall (ext : Agrees q p) {dst : Option Nat} {args : List Arg} {ghosts : List Spec}
    (valid : e ≠ .invalid) (bad : reach q s dst i args ghosts = .error e) :
    reach p s dst i args ghosts = .error e := by
  rcases ext.slot i with same | ⟨g,_,atQ⟩
  · have activate : call q s dst i args ghosts = call p s dst i args ghosts := by
      simp only [call,same,elemsEq ext,lendEq ext]
    simpa only [reach,same,serveEq ext,activate] using bad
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

theorem rejectedStatement (ext : Agrees q p) (valid : e ≠ .invalid)
    (bad : perform q s x = .error e) : perform p s x = .error e := by
  simp only [perform,bindError,mustError,reqError,mustOk,reqOk,valid,and_false,false_or] at bad ⊢
  obtain ⟨g,atQ,u,quiet,did⟩ := bad
  have lookup : ∃ h, p.fns[s.live.fid]? = some h ∧
      ∀ k, inside g s.live.store k = inside h s.live.store k := by
    rcases ext.slot s.live.fid with same | ⟨h,atP,masked⟩
    · exact ⟨g,same.symm.trans atQ,fun _ => rfl⟩
    · rw [masked] at atQ
      cases atQ
      exact ⟨h,atP,localEq _ _⟩
  obtain ⟨h,atP,same⟩ := lookup
  refine ⟨h,atP,u,quiet,?_⟩
  split at did
  · exact rejectedCall ext valid did
  · simp only [answerEq ext] at did
    exact did
  · simp only [same] at did
    exact did

theorem rejectedEffect (ext : Agrees q p) (valid : e ≠ .invalid)
    (bad : effectAt machine engine q f s c.live.stack = .error e) :
    effectAt machine engine p f s c.live.stack = .error e := by
  cases top : c.live.stack with
  | nil => rw [top] at bad; exact bad
  | cons head tail =>
    rw [top] at bad
    cases head with
    | loop _ phase => cases phase <;> exact bad
    | block w =>
      simp only [effectAt] at bad ⊢
      cases found : machine.fetch w with
      | none => rw [found] at bad; contradiction
      | some pair =>
        rw [found] at bad
        exact rejectedStatement ext valid bad

theorem rejectedRun (ext : Agrees q p) (valid : e ≠ .invalid)
    (bad : drive machine engine q f b n c s = .rejected e site ticks) :
    drive machine engine p f b n c s = .rejected e site ticks := by
  induction n generalizing c s with
  | zero => exact bad
  | succ n ih =>
    rw [drive] at bad ⊢
    split at bad
    · rename_i spent
      rw [if_pos spent]
      exact bad
    rename_i free
    rw [if_neg free]
    cases eff : effectAt machine engine q f s c.live.stack with
    | error why =>
      rw [eff] at bad
      cases bad
      rw [rejectedEffect ext valid eff]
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
        | rejected cause loc time =>
          rw [ran] at bad
          cases bad
          rw [ih ran]
          rfl
        | success a =>
          rw [ran] at bad
          contradiction
      · rename_i invalid
        rw [if_neg invalid]
        exact bad

theorem rejectedEntry (ext : Agrees q p) {vs : List Value} {stream : Oracle}
    (valid : e ≠ .invalid) (bad : Calls.enter q i vs b n stream = .rejected e site ticks) :
    Calls.enter p i vs b n stream = .rejected e site ticks := by
  unfold Calls.enter at bad ⊢
  split at bad
  · rename_i depth
    rw [if_pos depth]
    exact bad
  rename_i depth
  rw [if_neg depth]
  split at bad
  · rename_i g z index start
    have same : q.fns[i]? = p.fns[i]? := by
      rcases ext.slot i with same | ⟨h,_,masked⟩
      · exact same
      · simp [beginAt,masked] at start
    have first : beginAt machine p i = some z := by
      simpa only [beginAt,same] using start
    rw [same] at index
    rw [index,first]
    dsimp only
    rw [prepareEq ext] at bad
    cases ready : prepare p g vs with
    | none =>
      rw [ready] at bad
      cases bad
      contradiction
    | some t =>
      rw [ready] at bad
      exact rejectedRun ext valid bad
  · cases bad
    contradiction

/- The resource-only statements follow directly. -/
variable {dst : Option Nat} {args : List Arg} {ghosts : List Spec}

namespace Erased

theorem reachLimit (ext : Agrees q p) (bad : reach q s dst i args ghosts = .error .limit) :
    reach p s dst i args ghosts = .error .limit :=
  rejectedCall ext (by decide) bad

theorem performLimit (ext : Agrees q p) (bad : perform q s x = .error .limit) :
    perform p s x = .error .limit :=
  rejectedStatement ext (by decide) bad

theorem effectLimit (ext : Agrees q p)
    (bad : effectAt machine engine q f s c.live.stack = .error .limit) :
    effectAt machine engine p f s c.live.stack = .error .limit :=
  rejectedEffect ext (by decide) bad

theorem executeLimit (ext : Agrees q p)
    (bad : drive machine engine q f b n c s = .rejected .limit site ticks) :
    drive machine engine p f b n c s = .rejected .limit site ticks :=
  rejectedRun ext (by decide) bad

theorem enterLimit {vs : List Value} {input : Oracle} (ext : Agrees q p)
    (bad : Calls.enter q i vs b n input = .rejected .limit site ticks) :
    Calls.enter p i vs b n input = .rejected .limit site ticks :=
  rejectedEntry ext (by decide) bad

#print axioms reachLimit
#print axioms performLimit
#print axioms executeLimit
#print axioms enterLimit
end Erased

#print axioms rejectedRun
#print axioms rejectedEntry
#print axioms rejectedCall
#print axioms rejectedStatement
#print axioms rejectedEffect
end Makoto.S1.Raw.Full.Calls.Extend
