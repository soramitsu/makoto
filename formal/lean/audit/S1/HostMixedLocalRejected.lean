import HostMixedLocalActivated

/-! Preserve the no-allocation condition through all three steps
    taken after a refused spawn, including the atomic increment.
    A task invariant is needed only at the next shared copy. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Local
open Schema Raw.Full Raw.Full.Goal Mutex.Accept
open HostReserve.VC.Package.Echo.Parent (emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {a : HostBox.Request emptyObs}
    {s : Clock.Setup} {worker : Raw.Budget} {d : Clock.Delivery} {minimum slice : Nat}
    {m : Mutex.Machine} {spec : Contract} {r t : Mutex.Table}
    {q : Mutex.Start} {y : Clock.Denial}

def Free (p : Schema.Program) (a : HostBox.Request emptyObs) (r : Mutex.Table) :=
  ∀ i tag q, r.tasks.read i = some (.live tag q) → queryAt p a q = none

def SafeFrom (p : Schema.Program) (a : HostBox.Request emptyObs)
    (m : Mutex.Machine) (r : Mutex.Table) :=
  (∀ why, ¬ Tasks.Reachable m (.running r) (.fault why)) ∧ Quiet p a m r

theorem one (row : Choices.Solo r q) (unused : queryAt p a q = none) :
    Free p a r := by
  intro i tag u live
  by_cases main : i = 1
  · subst i
    cases Option.some.inj (live.symm.trans row.1)
    exact unused
  rw [row.2 _ main] at live
  contradiction

theorem extendLeft (go : Choices.Unique m r (.running t)) (here : Free p a r)
    (rest : SafeFrom p a m t) : SafeFrom p a m r := by
  constructor
  · intro why path
    rcases front path with bad|⟨u,step,tail⟩
    · contradiction
    rw [(go _).mp step] at tail
    exact rest.1 why tail
  intro v path
  rcases front path with same|⟨u,step,tail⟩
  · cases same
    exact here
  rw [(go _).mp step] at tail
  exact rest.2 v tail

theorem resting (scope : inspect p = true) (initial : Tasks.Pool.Valid spec 10 r)
    (rules : Tasks.AllGoals m spec)
    (closed : ∀ tag q, spec.frame tag q → ∀ w, ¬ Source q w) :
    SafeFrom p a m r := by
  have kept : ∀ z, Tasks.Reachable m (.running r) z → Tasks.State.valid spec 10 z := by
    intro z path
    induction path with
    | refl => exact initial
    | step _ step ih => exact step.preserves rules ih
  refine ⟨fun why path => kept _ path,?_⟩
  intro v path i tag q live
  have valid : Tasks.Pool.Valid spec 10 v := kept _ path
  cases hit : queryAt p a q with
  | none => rfl
  | some w => exact (closed tag q (valid.tasks.2 i _ live).2.2 w (source scope hit)).elim

theorem plain (ok : Clock.plain q = true) : queryAt p a q = none := by
  simp only [Clock.plain,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  have none : current q = none := ok.1.1.2
  simp [queryAt,wrapper,none]

theorem denied (h : Clock.Denied bs p a s worker d y) (size : 5 ≤ slice)
    (paid : 83 ≤ minimum ∨ 14 ≤ slice)
    (rest : SafeFrom p a (Clock.renew p a minimum slice worker) (y.table s d)) :
    SafeFrom p a (Clock.renew p a minimum slice worker) (d.rejected s) := by
  let run := Clock.renew p a minimum slice worker
  have convert : run.dispatch d.denied = .next y.reply := by
    have given := Clock.included d.denied minimum slice
    have ticks : d.denied.ctrl.ticks = 62 := h.prepared.cost
    rw [ticks] at given
    have step := h.convertAt (Clock.allowedUntil minimum slice d.denied)
    rw [if_pos (by omega)] at step
    exact step
  have count : run.dispatch y.reply = .atomic 2 3 (EchoCounter.op .failed y.charge.resume) := by
    have given := Clock.included y.reply minimum slice
    rw [h.received.1] at given
    have step := h.chargeAt (Clock.allowedUntil minimum slice y.reply)
    rw [if_pos (by omega)] at step
    exact step
  have copy : run.dispatch y.after = .next y.next := by
    have given : 83 ≤ Clock.allowedUntil minimum slice y.after := by
      rw [Clock.allowedUntil,h.counted.1]
      omega
    have step := h.copyAt (n := Clock.allowedUntil minimum slice y.after) (by omega)
    rw [if_pos given] at step
    exact step
  have final := extendLeft ((y.alone s d).go copy)
    (one (y.alone s d) (plain h.counted.2.1)) rest
  have mid := extendLeft (h.chargeOnly (m := run) rfl count)
    (one ((d.solo s).resume y.reply) (plain h.received.2)) final
  apply extendLeft ((d.solo s).go convert) _ mid
  apply one (d.solo s)
  apply (Clock.absent h.site _ _).2
  · change d.denied.ctrl.ticks < 64
    have t : d.denied.ctrl.ticks = 62 := h.prepared.cost
    omega
  · exact h.prepared.ready.depth

#print axioms one
#print axioms extendLeft
#print axioms resting
#print axioms plain
#print axioms denied
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Offset.Answers.Local
