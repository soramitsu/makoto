import HostSharedPlan
import HostViewLocal

/-! Follow a nested branch, rejoin a saved block or deliver the
    final value to the suspended activation. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence.Shared
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {f g entry : Func} {x : Window}
  {i h n H N site : Nat} {allow : Policy} {b : Raw.Budget} {Q : Machine.Goal Window}
  {slots : List Nat} {root : Origin} {obs : Machine.Obs} {sp : Schema.Span}
  {w : Effects.World} {t : Suspended} {I : Continue Window}
  {s : Store} {spine : Raw.Spine Window} {code : Block}

theorem branch (idx : p.fns[i]? = some f)
    {cond : Schema.Operand} {yes no : Block}
    (rest : machine.rest x = ⟨.If cond yes no,site,sp⟩::code) (quiet : Goal.stays cond = true)
    (one : plan p allow t.views yes = true) (two : plan p allow t.views no = true)
    (tail : plan p allow t.views code = true) (stacked : stack p allow t.views spine)
    (deadline : t.deadline ≤ H) (returnTo : Returns p f t I)
    (allowed : room N t.deadline n h) (length : Timing 0 h n (machine.rest x) spine)
    (left : Wrapper.Pending p f t.args (machine.rest x) s (Resumes p f t.args spine))
    (fresh : spent machine b (t.atPC i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b Q (inside p f i allow N H I) (t.atPC i x n spine)
      (effectAt machine (Machine.engine obs) p entry ⟨t.data i s,w,rs⟩
        (t.atPC i x n spine).live.stack) := by
  obtain ⟨next,found,after⟩ := unroll rest
  rw [rest] at length left
  simp only [show (t.atPC i x n spine).live.stack = .block x :: spine from rfl,effectAt,found,
    Machine.engine,Suspended.data]
  rcases Nested.branchLent (yes := yes) (no := no) idx quiet s (t.up::t.outer) (some t.dst)
    t.depth t.input t.views w rs with bad | ⟨v,read,run⟩
  · rw [bad]
    exact fun named => named.1 rfl
  rw [run]
  let taken := if v then yes else no
  have enough : ¬ n+1 > b.steps := by have := Nested.time found fresh; omega
  have ctrl : (Raw.step machine p b {condition := v} (t.atPC i x n spine)).state =
      t.atPC i (machine.start taken) (n+1) (.block next :: spine) := by
    simp [Suspended.atPC,Nested.pos,Raw.step,Raw.dispatch,found,Raw.fetch,Raw.locking,enough,
      Raw.plan,Raw.act,Raw.moving,Raw.Config.set,taken]
  simp only [localGoal,ctrl]
  apply resume (s := s) deadline returnTo (remains allowed (Nat.le_succ _))
  · rw [machine.init]; exact choose v after length
  · rw [machine.init]; unfold taken; split <;> assumption
  · rw [stack,after]; exact ⟨tail,stacked⟩
  · have cont : Resumes p f t.args (.block next :: spine) =
        fun u => Wrapper.Pending p f t.args code u (Resumes p f t.args spine) := by
      funext u
      rw [Resumes,after]
    rw [machine.init,cont]
    exact Wrapper.armJoin left read

theorem pop (empty : machine.rest x = [])
    (stacked : stack p allow t.views spine) (deadline : t.deadline ≤ H) (returnTo : Returns p f t I)
    (allowed : room N t.deadline n h) (length : Timing 0 h n (machine.rest x) spine)
    (left : Resumes p f t.args spine s) (rs : Machine.Tape obs) :
    localGoal p b Q (inside p f i allow N H I) (t.atPC i x n spine)
      (effectAt machine (Machine.engine obs) p entry ⟨t.data i s,w,rs⟩
        (t.atPC i x n spine).live.stack) := by
  have eq := machine.current x
  rw [empty,uncons] at eq
  have miss := Option.map_eq_none_iff.mp eq
  cases spine with
  | nil => contradiction
  | cons frame tail =>
    cases frame with
    | loop => contradiction
    | block y =>
      rw [Resumes] at left
      rw [stack] at stacked
      simp only [Suspended.atPC,Nested.pos,effectAt,miss,localGoal,Raw.step,Raw.dispatch,Raw.fetch,
        Raw.moving,Raw.Config.set]
      apply resume (x := y) (spine := tail) (s := s) deadline returnTo allowed _ stacked.1 stacked.2 left
      simpa only [Timing,empty,paths,pendingTicks] using length

theorem deliver (selected : selection p slots = true) (idx : p.fns[i]? = some f)
    (params : ∀ q ∈ f.params, q.mode ≠ .RefMut) (inv : Inv slots.contains root p b (t.atPC i x n spine) (t.data i s))
    {arg : Option Schema.Operand} (rest : machine.rest x = [⟨.Return arg,site,sp⟩])
    (returnTo : Returns p f t I)
    (allowed : room N t.deadline n h) (length : Timing 0 h n (machine.rest x) spine)
    (left : Wrapper.Pending p f t.args (machine.rest x) s (Resumes p f t.args spine))
    (fresh : spent machine b (t.atPC i x n spine) = false) (rs : Machine.Tape obs) :
    localGoal p b Q (inside p f i allow N H I) (t.atPC i x n spine)
      (effectAt machine (Machine.engine obs) p entry ⟨t.data i s,w,rs⟩
        (t.atPC i x n spine).live.stack) := by
  obtain ⟨next,found,_⟩ := unroll rest
  have early := smaller left length
  rw [rest] at left
  apply nullaryReturn (spine := spine) selected inv idx rfl rfl rfl rfl rfl found fresh rs
  intro v r u read typed sent shape
  have post := Wrapper.finishAny left.suffix (Goal.noKept params) read
  refine .inl (returnTo v r u typed post sent shape w (n+1) ?_)
  unfold room at allowed
  omega

#print axioms branch
#print axioms pop
#print axioms deliver
end Makoto.S1.HostLive.StaticFlow.Sequence.Shared
