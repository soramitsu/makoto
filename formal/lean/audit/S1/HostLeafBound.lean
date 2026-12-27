import HostLeafLogic

/-! A finite height for an ordinary execution tree, independent of the
    absolute clock and the frames saved by its caller. A successful edge
    which stays in this activation consumes one unit of height. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

variable {p : Schema.Program} {g : Func} {c z : Raw.Config Window} {s : Store}
  {b r : Raw.Budget} {k : Raw.Spine Window} {d : Full.Change}
  {Q : Store → Full.Value → Prop} {N M : Nat}

private theorem localAction {op : Raw.Op} (same : c.live.stack = z.live.stack)
    (left : (Raw.act machine b c op).state.saved = c.saved)
    (right : (Raw.act machine r z op).state.saved = z.saved) :
    (Raw.act machine b c op).state.live.stack = (Raw.act machine r z op).state.live.stack := by
  cases op <;> simp only [Raw.act,Raw.moving,Raw.Config.set,Raw.stop,same] at left right ⊢
  case jump => split <;> first | rfl | exact same
  case call _ _ fold =>
    cases fold <;> split at left <;> split at right
    all_goals first
      | have := congrArg List.length left; solve | simp at this
      | have := congrArg List.length right; solve | simp at this
      | rename_i h1 h2; simp only [h1,h2,if_true]; exact same
  case ret =>
    cases l : c.saved with
    | nil =>
      cases h : z.saved with
      | nil => exact same
      | cons => rw [h] at right; have := congrArg List.length right; simp at this
    | cons => rw [l] at left; have := congrArg List.length left; simp at this
  all_goals rfl

private theorem localControl [Meaning] (same : c.live.stack = z.live.stack)
    (ran : Goal.effect p g s c.live.stack = .ok d)
    (fresh : spent machine b c = false) (open' : spent machine r z = false)
    (left : (Raw.step machine p b d.advice c).state.saved = c.saved)
    (right : (Raw.step machine p r d.advice z).state.saved = z.saved) :
    (Raw.step machine p b d.advice c).state.live.stack =
      (Raw.step machine p r d.advice z).state.live.stack := by
  cases top : c.live.stack with
  | nil => simp only [Goal.effect,effectAt,top] at ran; contradiction
  | cons e tail =>
    have second := same.symm.trans top
    cases e with
    | loop l phase =>
      cases phase
      · have a : ¬ c.ticks+1 > b.steps := by simp [spent,top] at fresh; omega
        have h : ¬ z.ticks+1 > r.steps := by simp [spent,second] at open'; omega
        simp [Raw.step,top,second,Raw.dispatch,Raw.phaseStep,a,h,Raw.moving,Raw.Config.set]
      all_goals
        simp only [Raw.step,top,second,Raw.dispatch,Raw.phaseStep,Raw.stop,Raw.moving,Raw.Config.set] <;>
          (repeat' split) <;> first | rfl | exact same
    | block x =>
      cases found : machine.fetch x with
      | none => simp [Raw.step,top,second,Raw.dispatch,found,Raw.fetch,Raw.moving,Raw.Config.set]
      | some pair =>
        obtain ⟨stmt,next⟩ := pair
        simp only [Goal.effect,effectAt,top,found] at ran
        have calm := (Goal.calm p (f := g) (s := s) (i := stmt.kind) ran).1
        have one := Static.fetched' (p := p) top found (Goal.ticking fresh top found) calm
        have two := Static.fetched' (p := p) second found (Goal.ticking open' second found) calm
        rw [one] at left ⊢
        rw [two] at right ⊢
        exact localAction rfl left right

/-- A positive allowance for the remaining ordinary actions, including
    the return. Only movements within the current activation recurse. -/
def Bound (p : Schema.Program) (g : Func) : Raw.Spine Window → Store → Nat → Prop
  | _,_,0 => False
  | k,s,n+1 => ∀ d : Full.Change, Goal.effect p g s k = .ok d → d.result = none →
      Full.typed p g d.data = true → ∀ (c : Raw.Config Window) b, c.live.stack = k →
      spent machine b c = false → (Raw.step machine p b d.advice c).state.saved = c.saved →
      Bound p g (Raw.step machine p b d.advice c).state.live.stack d.data n

theorem Bound.pos (ok : Bound p g k s N) : 0 < N := by
  cases N with
  | zero => exact False.elim ok
  | succ => exact Nat.zero_lt_succ _

theorem Bound.mono (old : Bound p g k s N) (le : N ≤ M) : Bound p g k s M := by
  induction N generalizing k s M with
  | zero => exact False.elim old
  | succ n ih =>
    cases M with
    | zero => omega
    | succ m =>
      rw [Bound] at old ⊢
      intro d ran none typed c b top fresh saved
      exact ih (old d ran none typed c b top fresh saved) (Nat.le_of_succ_le_succ le)

theorem Leaf.bound [Meaning] (leaf : Leaf p g Q c s) : ∃ N, Bound p g c.live.stack s N := by
  induction leaf with
  | @move c s _ _ keep _ _ ih =>
    by_cases possible : ∃ e : Full.Change, Goal.effect p g s c.live.stack = .ok e ∧
        e.result = none ∧ Full.typed p g e.data = true
    · obtain ⟨e,ran,none,typed⟩ := possible
      have fresh := @Goal.room _ ⟨c.ticks+1,0⟩ c (Nat.le_refl _)
      obtain ⟨n,next⟩ := ih e ran none typed _ fresh
      refine ⟨n+1,?_⟩
      rw [Bound]
      intro d actual _ _ z r same ready stack
      rw [ran] at actual
      cases actual
      rw [← localControl same.symm ran fresh ready (keep e ran none typed _ fresh) stack]
      exact next
    · refine ⟨1,?_⟩
      rw [Bound]
      exact fun e ran none typed => False.elim (possible ⟨e,ran,none,typed⟩)

end Makoto.S1.HostLive.StaticFlow.Sequence
