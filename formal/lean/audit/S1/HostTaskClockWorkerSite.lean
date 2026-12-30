import HostTaskClockTwoTurns

/-! After the child enters the worker closure the listener's clock
    can no longer lend time to the worker. Check the worker site once
    and recover its dispatch under every listener allowance. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
variable {q : Mutex.Start} {d : Request} {x : Wrap} {rest : Mutex.Machine}

open Mutex.Accept
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {s : Setup}
    {z : Delivery} {minimum slice : Nat} {act : Mutex.Act}

def workerSite (p : Schema.Program) (q : Mutex.Start) : Bool :=
  (q.aux 1).isSome && (q.aux 9).isNone && (q.aux 14).isNone &&
    (make p root.budget q).isNone && (wrapper p root.budget q).isNone

theorem Prepared.workerAbsent (h : Prepared bs p a s worker z)
    (ok : workerSite p z.service = true) (n : Nat) :
    make p (recap a n).budget z.service = none ∧ wrapper p (recap a n).budget z.service = none := by
  have before : z.service.ctrl.ticks < root.budget.steps := by rw [h.run.2];decide
  have depth : (recap a n).budget.depth = root.budget.depth := h.ready.depth
  simp only [workerSite,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  constructor
  · cases made : make p (recap a n).budget z.service with
    | none => rfl
    | some d =>
      obtain ⟨_,_,call,_⟩ := (prepared made).source
      rw [(sameMake before call.room depth.symm p d 1).1,ok.1.2] at made
      contradiction
  cases packed : wrapper p (recap a n).budget z.service with
  | none => rfl
  | some x =>
    obtain ⟨_,_,_,_,call,_⟩ := (verified packed).call
    rw [(sameWrapper before call.room depth.symm p x grant).1,ok.2] at packed
    contradiction

theorem Prepared.workerAt (h : Prepared bs p a s worker z) (ok : workerSite p z.service = true)
    (chosen : Continuous.Rounds.action p worker z.service = act)
    (supported : act ≠ .fault .limit) (n : Nat) :
    (checkedMachine p (recap a n) worker).dispatch z.service = act := by
  have no := h.workerAbsent ok n
  simp only [workerSite,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨held,left⟩,right⟩,_⟩,_⟩ := ok
  have skip : Cycle.extra p (recap a n).budget z.service = none := by
    simp [Cycle.extra,h.run.2,guard]
  have pass : Growth.admission p z.service = none := by simp [Growth.admission,h.run.1,guard]
  have proceed : Relay.Entry.Socket.action p a.oracle worker z.service = act := by
    simp [Relay.Entry.Socket.action,h.run.2,held,chosen]
  have more : Relay.Entry.Socket.action p a.oracle worker z.service ≠ .fault .limit :=
    fun eq => supported (proceed.symm.trans eq)
  simp only [checkedMachine,machine,driver,no.1,fallback,no.2,
    unchanged (show z.service.ctrl.live.fid ≠ 10 by rw [h.run.1];decide),Rounds.workerTail,
    Echo.choices,left,right,Option.isSome_none,Bool.false_eq_true,ite_false,Growth.connected,
    pass,Rounds.service,held,h.run.2,show ((1 : Nat) == 0) = false by decide,Bool.and_false,
    Cycle.still skip]
  exact (Again.same more).trans proceed

#print axioms Prepared.workerAbsent
#print axioms Prepared.workerAt
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
