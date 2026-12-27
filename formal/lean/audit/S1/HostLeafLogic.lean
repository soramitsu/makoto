import DataGoalStack

/-! A checked ordinary body can run with suspended callers. Its private
    checker sees the current activation in isolation. Its actual control
    steps retain the suspended stack up to the return. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

private def alone (c : Raw.Config Window) : Raw.Config Window := {c with saved := []}

variable {p : Schema.Program} {g : Func} {c : Raw.Config Window} {s : Store}
  {b : Raw.Budget} {a : Advice} {Q : Store → Full.Value → Prop}

private theorem sameAction {op : Raw.Op}
    (go : (Raw.act machine b c op).status = .running)
    (stack : (Raw.act machine b c op).state.saved = c.saved) :
    (Raw.act machine b (alone c) op).state = alone (Raw.act machine b c op).state := by
  cases op <;> simp only [Raw.act,alone] at go stack ⊢
  case jump => split <;> rfl
  case call =>
    split at go
    · contradiction
    · split at stack
      · contradiction
      · have bad := congrArg List.length stack
        simp at bad
  case ret =>
    split at stack
    · rename_i eq
      simp [eq] at go
    · rename_i eq
      have bad := congrArg List.length stack
      simp [eq] at bad
  all_goals rfl

private theorem sameControl
    (go : (Raw.step machine p b a c).status = .running)
    (stack : (Raw.step machine p b a c).state.saved = c.saved) :
    (Raw.step machine p b a (alone c)).state = alone (Raw.step machine p b a c).state := by
  simp only [Raw.step,alone] at go stack ⊢
  cases top : c.live.stack with
  | nil => rfl
  | cons e k =>
    rw [top] at go stack
    cases e with
    | loop l phase =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep] <;> (repeat' split) <;> rfl
    | block x =>
      simp only [Raw.dispatch] at go stack ⊢
      cases read : machine.fetch x with
      | none => rfl
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        rw [read] at go stack
        simp only [Raw.fetch] at go stack ⊢
        split
        · rfl
        · rename_i skip
          simp only [skip] at go stack
          split
          · rfl
          · rename_i room
            simp only [room,if_false] at go stack
            exact sameAction go stack

/-- An ordinary execution tree. Each nonreturn edge certifies the actual
    machine state for every step budget which allows that edge. -/
inductive Leaf (p : Schema.Program) (g : Func) (Q : Store → Full.Value → Prop) :
    Raw.Config Window → Store → Prop where
  | move {c : Raw.Config Window} {s : Store}
      (quiet : Goal.Quiet c.live.stack)
      (safe : ∀ e, Goal.effect p g s c.live.stack = .error e → ¬ Static.Named e)
      (stack : ∀ d : Full.Change, Goal.effect p g s c.live.stack = .ok d → d.result = none →
        Full.typed p g d.data = true → ∀ b, spent machine b c = false →
        (Raw.step machine p b d.advice c).state.saved = c.saved)
      (next : ∀ d : Full.Change, Goal.effect p g s c.live.stack = .ok d → d.result = none →
        Full.typed p g d.data = true → ∀ b, spent machine b c = false →
        Leaf p g Q (Raw.step machine p b d.advice c).state d.data)
      (done : ∀ d v, Goal.effect p g s c.live.stack = .ok d → d.result = some v →
        Goal.Kept g d.data → Q d.data v) : Leaf p g Q c s

variable [Meaning]

private def leafLogic (ty : Static.Closed p g) (plain : ∀ q ∈ g.params, q.mode ≠ .RefMut)
    (Q : Store → Full.Value → Prop) : Goal.Logic p g Q where
  tot := true
  may _ := True
  low _ := True
  G _ c s := Static.Inv p g (alone c) s → Leaf p g Q c s
  print := fun top found _ _ inv => (Goal.noCall ty inv top found).elim
  input := fun top found _ _ inv => (Goal.noCall ty inv top found).elim
  call := fun top found _ _ _ _ inv => (Goal.noCall ty inv top found).elim
  move := by
    intro n c s quiet safe next done inv
    refine .move quiet safe ?_ ?_ done
    · intro d run none shape b left
      obtain ⟨_,⟨z,_,saved,_,step⟩,_⟩ := next d run none shape
      rw [(step b left).2,saved]
    · intro d run none shape b left
      obtain ⟨_,⟨z,stack,saved,_,step⟩,more⟩ := next d run none shape
      obtain ⟨go,state⟩ := step b left
      rw [state]
      apply more n z rfl stack
      have actual := sameControl go (by rw [state,saved])
      have progress := Static.advance (b := b) ty inv (show spent machine b (alone c) = false from left)
      have ran : effectAt machine Full.engine p g s (alone c).live.stack = .ok d :=
        (Goal.alike plain).trans run
      rw [ran] at progress
      rcases progress.2 with ⟨_,_,kept⟩ | ⟨_,v,yes,_⟩
      · rw [actual,state] at kept; exact kept
      · rw [none] at yes; contradiction

theorem leafStart {code : Block} {vs : List Full.Value} {rows : List Goal.Obligation}
    (ty : Static.Closed p g) (enough : g.params.length ≤ g.locals.length)
    (plain : ∀ q ∈ g.params, q.mode ≠ .RefMut) (finite : g.mayDiverge = false)
    (body : g.body = some code)
    (checked : Static.block p g code (Static.begin g) = some ⟨none,[]⟩)
    (generated : Goal.goals p g = some rows) (valid : ∀ o ∈ rows, o.Valid p)
    (good : Goal.Suits p g vs) (pre : Goal.Requires p g vs)
    (top : c.live.stack = [.block (machine.start code)]) :
    Leaf p g (Goal.Promises p g vs) c (Goal.loaded g vs) := by
  have model := Calls.freshModels enough good.count good.typed
  have shape := Static.shaped ty model
  refine Goal.runs (n := 0) (leafLogic ty plain (Goal.Promises p g vs)) generated body
    (fun o h _ => valid o h) (fun _ => finite) good pre (fun _ _ => id)
    (fun _ _ => trivial) (fun _ _ => trivial) shape rfl c top ?_
  refine ⟨rfl,Static.begin g,model,?_⟩
  change (Static.dest p g c.live.stack).next _
  rw [top]
  show Static.Flows p g (machine.rest (machine.start code)) (Static.begin g) _
  rw [machine.init]
  exact ⟨_,checked,by simp,by simp⟩

end Makoto.S1.HostLive.StaticFlow.Sequence
