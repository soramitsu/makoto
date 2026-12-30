import HostTaskClockWorkerSite

/-! A worker failure is independent of the listener clock. Either
    the launch itself is too expensive or the scheduler can run the
    failing worker before selecting the parent again. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

open Mutex.Accept
open Transcript.Startup.Guard (launch)
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup}
    {z : Delivery} {minimum slice : Nat}

def failedWorker (p : Schema.Program) (worker : Raw.Budget) (z : Delivery) : Bool :=
  workerSite p z.service && match Continuous.Rounds.action p worker z.service with
  | .fault .invalid => true
  | _ => false

theorem Prepared.workerReport (h : Prepared bs p a s worker z)
    (failed : failedWorker p worker z = true) (minimum slice : Nat) :
    let m := renew p a minimum slice worker
    if 62 ≤ allowedUntil minimum slice s.launch then
      Rounds.Reported m (launch s) .invalid else Rounds.Reported m (launch s) .limit := by
  intro m
  have offer : m.dispatch s.launch =
      if 62 ≤ allowedUntil minimum slice s.launch then
        .spawn 14 z.child (Mutex.Accept.back z.issued) else .fault .limit :=
    h.offerAt (allowedUntil minimum slice s.launch)
  split
  next fits =>
    rw [if_pos fits] at offer
    simp only [failedWorker,Bool.and_eq_true] at failed
    obtain ⟨site,act⟩ := failed
    split at act <;> try contradiction
    rename_i bad
    have workerMove : m.dispatch z.child = .next z.service :=
      (h.workerStep (allowedUntil minimum slice z.child)).1
    have fork : Tasks.Step m (.running (launch s)) (.running (z.fork s)) :=
      (Choices.forkStep (s.alone.row offer)).mpr (.inr rfl)
    have step : Tasks.Step m (.running (z.fork s))
        (.running ((z.fork s).resume 2 14 z.service)) := by
      apply Tasks.Step.schedule (z.pair s).worker
      rw [workerMove]
      exact .next
    exact ⟨(z.fork s).resume 2 14 z.service,2,14,z.service,.step (.step .refl fork) step,
      ((z.pair s).right z.service).worker,h.workerAt site bad (by simp) (allowedUntil minimum slice z.service)⟩
  next short =>
    rw [if_neg short] at offer
    exact ⟨s.before,1,10,s.launch,.refl,rfl,offer⟩

theorem Prepared.workerRequired (h : Prepared bs p a s worker z)
    (clear : Clear p a s minimum slice worker) : failedWorker p worker z = false := by
  cases result : failedWorker p worker z with
  | false => rfl
  | true =>
    have bad := h.workerReport result minimum slice
    dsimp only at bad
    split at bad <;> exact False.elim (clear _ bad)

#print axioms Prepared.workerReport
#print axioms Prepared.workerRequired
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
