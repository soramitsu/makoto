import HostTaskPeakChecks

/-! A continuing instruction is unchanged under any larger clock
    and depth. This lets a parent and worker use separate local
    limits and share a single upper bound in the termination proof. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
open Raw
variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {xs : List Stmt} {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}
variable {s z : Raw.Config Window} {a : Advice} {v : Raw.Frame Window}
    {k out : Spine Window} {c : Cont Window} {root : Raw.Block} {l : Raw.Loop}

variable {big : Raw.Budget} {op : Raw.Op}

structure Contains (big b : Raw.Budget) : Prop where
  steps : b.steps ≤ big.steps
  depth : b.depth ≤ big.depth

theorem Contains.action (up : Contains big b)
    (ran : Raw.continuing (Raw.act Raw.machine b s op).status = true) :
    Raw.act Raw.machine big s op = Raw.act Raw.machine b s op := by
  cases op <;> try rfl
  simp only [Raw.act] at ran ⊢
  split at ran
  · contradiction
  next room =>
    have depth := up.depth
    rw [if_neg (by omega),if_neg room]

theorem Contains.step (up : Contains big b)
    (ran : Raw.continuing (Raw.step Raw.machine p b a s).status = true) :
    Raw.step Raw.machine p big a s = Raw.step Raw.machine p b a s := by
  unfold Raw.step at ran ⊢
  cases stack : s.live.stack with
  | nil => rfl
  | cons cont k =>
    rw [stack] at ran
    cases cont with
    | block w =>
      simp only [Raw.dispatch,Raw.fetch] at ran ⊢
      split at ran
      next miss => rfl
      next st next hit =>
        split at ran
        next wait => simp only [if_pos wait]
        next go =>
          simp only [if_neg go]
          split at ran
          · contradiction
          next room =>
            have le := up.steps
            rw [if_neg (by omega),if_neg room]
            exact up.action ran
    | loop l phase fresh =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep] at ran ⊢ <;> try rfl
      split at ran
      · contradiction
      next room =>
        have le := up.steps
        rw [if_neg (by omega),if_neg room]

theorem Passage.larger (path : Passage p b s z) (up : Contains big b) :
    Passage p big s z := by
  induction path with
  | one go =>
    rw [← up.step go]
    exact .one (by rw [up.step go];exact go)
  | join _ _ l r => exact .join l r

theorem Passage.prefix {S V E : Type} {engine : Raw.Full.Engine S V E}
    {u v : S} {mid : Raw.Config Window}
    (path : Live Raw.machine engine p f b n s u mid v)
    (tail : Passage p b mid z) : Passage p b s z := by
  induction path with
  | here => exact tail
  | more go _ ih => exact .join (.one (by rw [go.2.2.1];rfl)) (ih tail)

theorem Passage.running {tape : List Advice} {mid : Raw.Config Window}
    (run : Raw.run Raw.machine p b s tape = (.running,mid))
    (tail : Passage p b mid z) : Passage p b s z := by
  induction tape generalizing s with
  | nil =>
    simp only [Raw.run,Prod.mk.injEq] at run
    exact run.2.symm ▸ tail
  | cons hd rest ih =>
    rw [Raw.run] at run
    split at run
    next go => exact .join (.one go) (ih run)
    next halted =>
      have status := (Prod.mk.inj run).1
      rw [status] at halted
      exact (halted rfl).elim

#print axioms Contains.action
#print axioms Contains.step
#print axioms Passage.larger
#print axioms Passage.prefix
#print axioms Passage.running
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
