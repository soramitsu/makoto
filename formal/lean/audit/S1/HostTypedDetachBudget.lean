import HostTypedDetachBytes
import HostFuelTick

/-! Increasing the global clock and depth preserves any cooperative
    execution which did not end in one of those two resource faults.
    This includes switched tasks, worker returns, deadlock and other
    failures. The same answer stream drives both executions. -/
namespace Makoto.S1.Cooperative.Network.Typed.Detach
open Schema
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {C V : Type} {cur : Raw.Cursor C} {p : Schema.Program}
    {b big : Raw.Budget} {codes : Codes V} {s : System C V}

def Within (b big : Raw.Budget) (out : Terminal V) : Prop :=
  out ≠ .fault .steps ∧ (out = .fault .depth → b.depth = big.depth)

private def Allowed (b big : Raw.Budget) (out : Raw.Status) : Prop :=
  out ≠ .abort .steps ∧ (out = .abort .depth → b.depth = big.depth)

private theorem actSame {q : Raw.Config C} {op : Raw.Op} (deep : b.depth ≤ big.depth)
    (ok : Allowed b big (Raw.act cur b q op).status) :
    Raw.act cur big q op = Raw.act cur b q op := by
  cases op <;> try rfl
  simp only [Raw.act] at ok ⊢
  split at ok
  next limit =>
    have eq := ok.2 rfl
    rw [if_pos (by omega),if_pos limit]
  next limit => rw [if_neg (by omega),if_neg limit]

private theorem stepSame {q : Raw.Config C} {ad : Raw.Advice}
    (long : b.steps ≤ big.steps) (deep : b.depth ≤ big.depth)
    (ok : Allowed b big (Raw.step cur p b ad q).status) :
    Raw.step cur p big ad q = Raw.step cur p b ad q := by
  unfold Raw.step at ok ⊢
  cases stack : q.live.stack with
  | nil => rfl
  | cons head rest =>
    rw [stack] at ok
    cases head with
    | block w =>
      simp only [Raw.dispatch,Raw.fetch] at ok ⊢
      split at ok
      · rfl
      split at ok
      next wait => rw [if_pos wait,if_pos wait]
      next move =>
        simp only [if_neg move]
        split at ok
        · exact False.elim (ok.1 rfl)
        next limit =>
          rw [if_neg (by omega),if_neg limit]
          exact actSame deep ok
    | loop l phase fresh =>
      cases phase <;> simp only [Raw.dispatch,Raw.phaseStep] at ok ⊢ <;> try rfl
      split at ok
      · exact False.elim (ok.1 rfl)
      next limit => rw [if_neg (by omega),if_neg limit]

variable [DecidableEq V]

private theorem allowed {op : Op} {a : Network.Answer V} {e : Raw.Event C}
    (ok : Within b big (commit cur p codes s a op e).pool.stop) : Allowed b big e.status := by
  constructor
  · intro bad
    exact ok.1 (by simp only [commit,bad,transit])
  · intro bad
    exact ok.2 (by simp only [commit,bad,transit])

theorem tickSame {a : Network.Answer V} (long : b.steps ≤ big.steps) (deep : b.depth ≤ big.depth)
    (ok : Within b big (tick cur p b codes s a).pool.stop) :
    tick cur p big codes s a = tick cur p b codes s a := by
  unfold tick at ok ⊢
  split at ok <;> try rfl
  split at ok <;> try rfl
  exact congrArg (commit cur p codes s a _) (stepSame long deep (allowed ok))

theorem runSame {xs : List (Network.Answer V)}
    (long : b.steps ≤ big.steps) (deep : b.depth ≤ big.depth)
    (ok : Within b big (run cur p b codes s xs).pool.stop) :
    run cur p big codes s xs = run cur p b codes s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    let t := tick cur p b codes s a
    change Within b big (run cur p b codes t xs).pool.stop at ok
    have before : Within b big t.pool.stop := by
      by_cases live : t.pool.stop = .live
      · simp [Within,live]
      · rwa [Network.stopped _ _ _ _ _ _ live] at ok
    change run cur p big codes (tick cur p big codes s a) xs = run cur p b codes t xs
    rw [tickSame long deep before]
    exact ih ok

open Registry.Fuel (estimate transitSpent liveStatus)

private theorem paid {a : Network.Answer V} (room : s.pool.spent ≤ b.steps)
    (ok : (tick cur p b codes s a).pool.stop = .live) :
    (tick cur p b codes s a).pool.spent ≤ b.steps := by
  unfold tick at ok ⊢
  split at ok
  · split at ok
    · contradiction
    rename_i q _
    let op := command cur p q
    let e := Raw.step cur p b (advise s.pool a op) {q with ticks := s.pool.spent}
    let t := transit codes {s.pool with spent := e.state.ticks} a op e.status e.mark
    have live : t.stop = .live := ok
    have step : t.spent = e.state.ticks := transitSpent _ _ _ _ _ _
    have bound := estimate (cur := cur) (p := p) (b := b) (e := e)
      (cfg := {q with ticks := s.pool.spent}) (a := advise s.pool a op) rfl (liveStatus live) room
    exact Nat.le_trans (Nat.le_of_eq step) bound.2.1
  · exact room

private theorem withinLimit {xs : List (Network.Answer V)} (room : s.pool.spent ≤ b.steps)
    (ok : (run cur p b codes s xs).pool.stop = .live) :
    (run cur p b codes s xs).pool.spent ≤ b.steps := by
  induction xs generalizing s with
  | nil => exact room
  | cons a xs ih =>
    let t := tick cur p b codes s a
    change (run cur p b codes t xs).pool.stop = .live at ok
    have next : t.pool.stop = .live := by
      by_cases live : t.pool.stop = .live
      · exact live
      · rwa [Network.stopped _ _ _ _ _ _ live] at ok
    exact ih (paid room next) ok

theorem liveBound {xs : List (Network.Answer V)}
    (ok : (run cur p b codes s xs).pool.stop = .live) :
    (run cur p b codes s xs).pool.spent ≤ max s.pool.spent b.steps := by
  let top := {b with steps := max s.pool.spent b.steps}
  have same : run cur p top codes s xs = run cur p b codes s xs :=
    runSame (Nat.le_max_right _ _) (Nat.le_refl _) (by simp [Within,ok])
  rw [← same]
  apply withinLimit (b := top) (Nat.le_max_left _ _)
  rwa [same]

#print axioms liveBound
#print axioms tickSame
#print axioms runSame
end Makoto.S1.Cooperative.Network.Typed.Detach
