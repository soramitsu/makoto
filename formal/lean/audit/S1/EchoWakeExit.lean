import EchoWakeBound

/-! Bounded shutdown once the wait loop is entered. A return is
    enabled at a stop stage. Other live workers can still be selected
    while it is enabled. No assumption of fair choices is required. -/

namespace Makoto.S1.EchoWake
open Schema Tasks Raw.Full EchoCounter
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {d : Context} {s r : Scene} {z : Stage} {u : ServicePool}
  {f : Site → Stmt} {i tag : Nat} {q : Frame}

def Finishes (d : Context) (f : Site → Stmt) : Nat → Scene → Prop
  | 0,_ => False
  | n+1,s =>
    (Ending s ∨ ∃ r, Move d s r) ∧
    (Ending s → Complete d.entry d.limit d.id d.cell f s.pool ∧
      Step d.machine (.running s.pool) (.exit (number 0 .U8))) ∧
    (∀ r, Move d s r → Finishes d f n r)

theorem terminates (ok : Valid d f) (safe : Safe d s) :
    Finishes d f (budget s + 1) s := by
  suffices ∀ n s, Safe d s → budget s < n → Finishes d f n s from
    this _ _ safe (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro s _ lt; omega
  | succ n ih =>
    intro s good lt
    refine ⟨progress ok good,returns ok good,fun r step =>
      ih _ (invariant ok good step) ?_⟩
    have less := decreases ok good.1 step
    omega

theorem reachableExit {n : Nat} (good : Active d s) (run : Finishes d f n s) :
    Reachable d.machine (.running (beginPool d.id d.cell)) (.exit (number 0 .U8)) := by
  induction n generalizing s with
  | zero => exact False.elim run
  | succ n ih =>
    rcases run.1 with exit | ⟨r,step⟩
    · exact .step good.1 (run.2.1 exit).2
    · exact ih (preserves good step) (run.2.2 r step)

def Polling (d : Context) (u : ServicePool) (l : Nat) :=
  Running d.entry d.limit d.id d.cell u ∧
  u.tasks.read mainId = some (.live d.tag (.poll l))

theorem fromPoll {l : Nat} (ok : Valid d f) (poll : Polling d u l) (credit : Bool) :
    d.limit ≠ 0 ∧ l = d.limit ∧
    Finishes d f (8 * remaining u + ticks (.load credit) + 1) ⟨u,.load credit⟩ ∧
    Reachable d.machine (.running (beginPool d.id d.cell)) (.exit (number 0 .U8)) := by
  obtain ⟨nonzero,eq,_⟩ := atLoad ok.1 ok.2.1 ok.2.2 poll.1 poll.2
  subst l
  have safe : Safe d ⟨u,.load credit⟩ := ⟨⟨poll.1,poll.2⟩,fun h => False.elim h⟩
  have done := terminates ok safe
  exact ⟨nonzero,rfl,done,reachableExit safe.1 done⟩

theorem released {bs : List UInt8} (checked : review bs = true) :
    ∃ p g f, (∀ q, Raw.Represents bs q ↔ q = p) ∧ executable p = true ∧
      p.fns[10]? = some g ∧ locations p = some f ∧
      ∀ (d : Context), d.entry = g → d.limit ≤ ceiling → 0 < d.id →
      ∀ u l, Polling d u l → ∀ credit,
        d.limit ≠ 0 ∧ l = d.limit ∧
        Finishes d f (8 * remaining u + ticks (.load credit) + 1) ⟨u,.load credit⟩ ∧
        Reachable d.machine (.running (beginPool d.id d.cell)) (.exit (number 0 .U8)) := by
  obtain ⟨p,g,f,unique,good,entry,_,sites,read⟩ := reviewed checked
  exact ⟨p,g,f,unique,good,entry,sites,fun _ _ bound pos _ _ poll =>
    fromPoll ⟨bound,pos,read⟩ poll⟩

#print axioms terminates
#print axioms released
end Makoto.S1.EchoWake
