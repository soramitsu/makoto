import audit.NativeProof.SchedulerGoal

namespace NativeProof.SchedulerPruned
open Scheduler TranslateRoots

/-- Observe the final cut cursor. Each split uses the same choose and commit
functions as the ordinary expansion. -/
def run (g : Graph) (h : Hints) (width : Nat) : Nat → State → Option Branches
  | 0,_ => none
  | fuel+1,⟨x,(stack,bs)⟩ =>
    match x.cursors,stack with
    | [],[] => match x.cuts with | .replay [] => some bs | _ => none
    | c::rest,top::tail => do
      let .go event next := choose g h width x c rest top bs.length | none
      let v ← commit event (top::tail,bs)
      run g h width fuel ⟨next,v⟩
    | _,_ => none

theorem run_agrees (g : Graph) (h : Hints) (width fuel : Nat) (s : State) (bs : Branches)
    (ok : run g h width fuel s = some bs) : Scheduler.run g h width fuel s = .complete bs := by
  induction fuel generalizing s with
  | zero => cases ok
  | succ fuel ih =>
    obtain ⟨x,stack,rows⟩ := s
    cases cursors : x.cursors with
    | nil =>
      cases stack with
      | cons => simp [run,cursors] at ok
      | nil =>
        cases choice : x.cuts <;> simp [run,cursors,choice] at ok
        case replay remaining => cases remaining <;> simp_all [Scheduler.run]
    | cons c rest =>
      cases stack with
      | nil => simp [run,cursors] at ok
      | cons top tail =>
        cases command : choose g h width x c rest top rows.length with
        | reject => simp [run,cursors,command] at ok
        | go evt ctl =>
          cases next : commit evt (top::tail,rows) with
          | none => simp [run,cursors,command,next] at ok
          | some v =>
            simp only [Scheduler.run,cursors,command,next]
            apply ih ⟨ctl,v⟩
            simpa [run,cursors,command,next] using ok

/-- Zero cannot be consumed because the first split index is one. The
expansion leaves it unused, and a selection with an unused position is
refused. -/
def ordered (cs : List Nat) : Bool :=
  decide (cs.length ≤ SchedulerSource.maxBranches ∧ cs.Pairwise (· < ·) ∧ 0 ∉ cs)

def beginReplay (g : Graph) (roots : List (Nat × Bool)) (cs : List Nat) (h : Hints)
    (width fuel : Nat) : Option Branches :=
  if !ordered cs then none else
  match InitialCase.initialState g roots with
  | none => if cs.isEmpty then some [] else none
  | some s =>
    let changed := (((InitialCase.constants g ++ roots).map Prod.fst).eraseDups).reverse
    run g h width fuel ⟨{cursors := [⟨changed,[],[],none⟩],cuts := .replay cs},([⟨s,[]⟩],[])⟩

theorem begin_agrees (g : Graph) (roots : List (Nat × Bool)) (cs : List Nat) (h : Hints)
    (w f : Nat) (rows : Branches) (ok : beginReplay g roots cs h w f = some rows) :
    Scheduler.beginRun g roots (.replay cs) h w f = .complete rows := by
  cases valid : ordered cs with
  | false => simp [beginReplay,valid] at ok
  | true =>
    cases initial : InitialCase.initialState g roots with
    | none =>
      cases cs <;> simp [beginReplay,valid,initial] at ok
      subst rows; simp [Scheduler.beginRun,initial]
    | some s =>
      simp only [beginReplay,valid,initial,Bool.not_true,Bool.false_eq_true,if_false] at ok
      simpa only [Scheduler.beginRun,initial] using run_agrees g h w f _ _ ok

def lower (g : Graph) (claim : Result) (hs : List Hyp) (ls : List (Nat × Nat)) (cs : List Nat)
    (h : Hints) (w f : Nat) (cols : List Nat) : Option Branches := do
  let roots ← assemble claim hs ls
  let rows ← beginReplay g roots cs h w f
  return finish cols rows

theorem lower_agrees (g : Graph) (claim : Result) (hs : List Hyp) (ls : List (Nat × Nat)) (cs : List Nat)
    (h : Hints) (w f : Nat) (cols : List Nat) (rows : Branches) (ok : lower g claim hs ls cs h w f cols = some rows) :
    Scheduler.lower g claim hs ls (.replay cs) h w f cols = .complete rows := by
  obtain ⟨roots,built,raw,gets,ret⟩ := (show ∃ roots, assemble claim hs ls = some roots ∧
      ∃ raw, beginReplay g roots cs h w f = some raw ∧ finish cols raw = rows by
    simpa only [lower,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] using ok)
  simp [Scheduler.lower,built,begin_agrees _ _ _ _ _ _ _ gets,ret]

end NativeProof.SchedulerPruned
