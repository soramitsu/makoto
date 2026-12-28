import HostEngine

/-! Total weakest preconditions for finite executions with completed
    host calls. A postcondition sees the final cursor, ordinary call state,
    host world and returned value. It cannot inspect future replies.
    Execution itself is Raw.Full.drive, including on the continuation. -/
namespace Makoto.S1.HostLive.Machine
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev Goal (C : Type) := Raw.Config C → Calls.State → Effects.World → Raw.Full.Value → Prop

variable {C : Type} {obs : Obs} {p : Schema.Program} {f g : Func} {k : StmtKind}
  {m : Calls.State} {a : Site} {w : Effects.World} {b : Raw.Budget} {n : Nat}
  {cur : Raw.Cursor C} {c z : Raw.Config C} {sp : Schema.Span} {i : Nat}
  {x next : C} {stack : Raw.Spine C} {adv : Raw.Advice} {t : Calls.State}
  {v : Raw.Full.Value} {Q : Goal C}

abbrev Result (C : Type) (obs : Obs) := Outcome C (Memory obs) Raw.Full.Value Raw.Full.Fault

def Returns (Q : Goal C) : Result C obs → Prop
  | .success out => Q out.state out.memory.calls out.memory.world out.value
  | .rejected .. => False

def WP (cur : Raw.Cursor C) (p : Schema.Program) (f : Func) (obs : Obs)
    (b : Raw.Budget) (n : Nat) (c : Raw.Config C) (m : Calls.State) (w : Effects.World)
    (Q : Goal C) : Prop :=
  ∀ rs : Tape obs, Returns Q (drive cur (engine obs) p f b n c ⟨m,w,rs⟩)

theorem wpCorrect (wp : WP cur p f obs b n c m w Q) (distinct : (Calls.engine.books m).Nodup)
    (rs : Tape obs) :
    ∃ out, drive cur (engine obs) p f b n c ⟨m,w,rs⟩ = .success out ∧
      Q out.state out.memory.calls out.memory.world out.value ∧
      Raw.Full.Correct cur (engine obs) p f b c ⟨m,w,rs⟩ out := by
  specialize wp rs
  cases run : drive cur (engine obs) p f b n c ⟨m,w,rs⟩ with
  | rejected => rw [run] at wp; exact False.elim wp
  | success out => rw [run] at wp; exact ⟨out,rfl,wp,correct distinct run⟩

theorem wpZero : ¬ WP cur p f obs b 0 c m w Q := by
  obtain ⟨rs⟩ := possible obs
  exact fun wp => wp rs

theorem wpSpent (spent' : spent cur b c = true) : ¬ WP cur p f obs b (n+1) c m w Q := by
  obtain ⟨rs⟩ := possible obs
  intro wp
  specialize wp rs
  simp only [drive,spent',ite_true,Returns] at wp

private theorem before (d : Change obs) (r : Result C obs) :
    Returns Q (r.before d) ↔ Returns Q r := by cases r <;> rfl

/-- One running step in the existing driver. Its accounting record has
    no effect on a predicate of the final state and value. -/
theorem nextStep {s r : Memory obs}
    (room : spent cur b c = false)
    (act : effectAt cur (engine obs) p f s c.live.stack = .ok ⟨r,adv,none⟩)
    (shape : Calls.shape p r.calls = true)
    (ctrl : (Raw.step cur p b adv c).status = .running) :
    Returns Q (drive cur (engine obs) p f b (n+1) c s) ↔
    Returns Q (drive cur (engine obs) p f b n (Raw.step cur p b adv c).state r) := by
  have typed : (engine obs).shape p f r = true := shape
  rw [drive]
  simp only [room,Bool.false_eq_true,ite_false,act,typed,ite_true,ctrl,before]

/-- A host call takes one ordinary tick and leaves both continuations
    and the remaining depth intact. -/
def after (c : Raw.Config C) (next : C) (stack : Raw.Spine C) : Raw.Config C :=
  {c with live := {c.live with stack := .block next :: stack,waited := false}, ticks := c.ticks+1}

theorem hostControl (top : c.live.stack = .block x :: stack)
    (found : cur.fetch x = some (⟨k,i,sp⟩,next)) (ok : check p m k = some (g,a))
    (room : c.ticks < b.steps) :
    Raw.step cur p b {} c = ⟨.next,.running,after c next stack⟩ := by
  obtain ⟨_,args,rfl,decl,idx,body⟩ := called ok
  have enough : ¬ c.ticks + 1 > b.steps := by omega
  simp only [Raw.step,top,Raw.dispatch,found,Raw.fetch,Raw.locking,Bool.false_and,
    Bool.false_eq_true,ite_false,enough,Raw.plan,Raw.invoke,idx,body]
  rfl

private theorem hostNext {r : Store} {u : Effects.World} {rs : Tape obs}
    (top : c.live.stack = .block x :: stack)
    (found : cur.fetch x = some (⟨k,i,sp⟩,next)) (ok : check p m k = some (g,a))
    (typed : Calls.shape p m = true) (room : c.ticks < b.steps)
    (done : HostLive.step p g k obs m.live.store w (rs 0 a).val = some (r,u)) :
    Returns Q (drive cur (engine obs) p f b (n+1) c ⟨m,w,rs⟩) ↔
    Returns Q (drive cur (engine obs) p f b n (after c next stack) ⟨put m r,u,tail rs⟩) := by
  have act : effectAt cur (engine obs) p f ⟨m,w,rs⟩ c.live.stack =
      .ok {data := ⟨put m r,u,tail rs⟩} := by
    rw [top,effectAt,found]
    exact host ok done
  have fresh : spent cur b c = false := by simp [spent,top,found,room]
  have ctrl := hostControl top found ok room
  rw [nextStep fresh act (hostShape ok done typed) (by rw [ctrl]),ctrl]

/-- Exact rule for the host transition followed by an arbitrary ordinary
    or mixed computation. Every logical post-state can be reached with
    every possible suffix of choices, including under saved activations. -/
theorem wpHost (top : c.live.stack = .block x :: stack)
    (found : cur.fetch x = some (⟨k,i,sp⟩,next)) (ok : check p m k = some (g,a))
    (typed : Calls.shape p m = true) :
    WP cur p f obs b (n+1) c m w Q ↔
    c.ticks < b.steps ∧ ∀ out u, Post obs a m.live.store w out u →
      WP cur p f obs b n (after c next stack) (put m out) u Q := by
  constructor
  · intro wp
    have room : c.ticks < b.steps := by
      apply Classical.byContradiction
      intro blocked
      exact wpSpent (by simp [spent,top,found,Nat.le_of_not_lt blocked]) wp
    refine ⟨room,?_⟩
    intro out u post rs
    have prep := (checked ok).2.1
    obtain ⟨r,done⟩ := (exactStep prep).mpr post
    obtain ⟨tape,head,last⟩ := extend ((completed prep).mp done).1 rs
    rw [← head] at done
    have suffices' := (hostNext top found ok typed room done).mp (wp tape)
    rw [last] at suffices'
    exact suffices'
  · rintro ⟨room,all⟩ rs
    obtain ⟨out,u,done⟩ := admitted ok rs w
    exact (hostNext top found ok typed room done).mpr
      (all out u ((exactStep (checked ok).2.1).mp ⟨_,done⟩) (tail rs))

/-- Invalid host checks, including an attempted write into a shared
    view, cannot satisfy any total postcondition. -/
theorem wpInvalid (top : c.live.stack = .block x :: stack)
    (found : cur.fetch x = some (⟨k,i,sp⟩,next)) (tag : marked p k = true)
    (bad : check p m k = none) : ¬ WP cur p f obs b (n+1) c m w Q := by
  obtain ⟨rs⟩ := possible obs
  intro wp
  specialize wp rs
  have err : effectAt cur (engine obs) p f ⟨m,w,rs⟩ c.live.stack = .error .invalid := by
    rw [top,effectAt,found]
    change perform p ⟨m,w,rs⟩ k = .error .invalid
    simp [perform,tag,bad]
  rw [drive] at wp
  dsimp only at wp
  split at wp <;> simp only [err,Returns] at wp

def Plain (cur : Raw.Cursor C) (p : Schema.Program) : Raw.Spine C → Prop
  | .block x :: _ => ∀ stmt next, cur.fetch x = some (stmt,next) → marked p stmt.kind = false
  | _ => True

/-- Any non-host effect is exactly the original calling engine.
    No choice is used, including for the saved-caller return case. -/
theorem unchanged (s : Memory obs) {ks : Raw.Spine C} (plain : Plain cur p ks) :
    effectAt cur (engine obs) p f s ks = ordinary s (effectAt cur Calls.engine p f s.calls ks) := by
  match ks with
  | [] => rfl
  | .loop l phase _ :: _ => cases phase <;> rfl
  | .block x :: _ =>
    rw [effectAt,effectAt]
    cases found : cur.fetch x with
    | none => rfl
    | some pair =>
      obtain ⟨stmt,next⟩ := pair
      change perform p s stmt.kind = ordinary s (Calls.perform p s.calls stmt.kind)
      rw [perform,plain stmt next found]
      rfl

theorem wpNext (plain : Plain cur p c.live.stack) (room : spent cur b c = false)
    (act : effectAt cur Calls.engine p f m c.live.stack = .ok ⟨t,adv,none⟩)
    (typed : Calls.shape p t = true) (ctrl : (Raw.step cur p b adv c).status = .running) :
    WP cur p f obs b (n+1) c m w Q ↔ WP cur p f obs b n (Raw.step cur p b adv c).state t w Q := by
  apply forall_congr'
  intro rs
  have lifted : effectAt cur (engine obs) p f ⟨m,w,rs⟩ c.live.stack = .ok ⟨⟨t,w,rs⟩,adv,none⟩ := by
    rw [unchanged _ plain,act]
    rfl
  exact nextStep room lifted typed ctrl

theorem wpReturn (plain : Plain cur p c.live.stack) (room : spent cur b c = false)
    (act : effectAt cur Calls.engine p f m c.live.stack = .ok ⟨t,adv,some v⟩)
    (typed : Calls.shape p t = true) (ctrl : (Raw.step cur p b adv c).status = .returned)
    (finish : Calls.finish p t v = true) :
    WP cur p f obs b (n+1) c m w Q ↔ Q (Raw.step cur p b adv c).state t w v := by
  have one (rs : Tape obs) : Returns Q (drive cur (engine obs) p f b (n+1) c ⟨m,w,rs⟩) ↔
      Q (Raw.step cur p b adv c).state t w v := by
    have lifted : effectAt cur (engine obs) p f ⟨m,w,rs⟩ c.live.stack = .ok ⟨⟨t,w,rs⟩,adv,some v⟩ := by
      rw [unchanged _ plain,act]
      rfl
    have shape : (engine obs).shape p f ⟨t,w,rs⟩ = true := typed
    have good : (engine obs).finish p f ⟨t,w,rs⟩ v = true := finish
    rw [drive]
    simp only [room,Bool.false_eq_true,ite_false,lifted,shape,ite_true,ctrl,good,Returns]
  obtain ⟨tape⟩ := possible obs
  exact ⟨fun wp => (one tape).mp (wp tape),fun post rs => (one rs).mpr post⟩

#print axioms wpCorrect
#print axioms wpHost
#print axioms wpInvalid
#print axioms wpNext
#print axioms wpReturn
end Makoto.S1.HostLive.Machine
