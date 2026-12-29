import HostTaskClockSpawn
import HostTaskClockJobs

/-! Lift an enabled socket action through the actual constructor,
    option and worker dispatchers. At either ordinary parent site
    a shorter clock cannot turn a missing constructor into a match. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC (actual)
open HostReserve.VC.Package.Echo.Parent (root grant emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {q : Mutex.Start} {d : Request}
    {rest : Mutex.Machine} {why : Raw.Full.Fault} {drivers : Drivers}

open Mutex.Accept
variable {a : HostBox.Request emptyObs} {worker b : Raw.Budget} {act : Mutex.Act}

def socketSite (p : Schema.Program) (q : Mutex.Start) : Bool :=
  q.ctrl.live.fid == 10 && (q.aux 1).isNone && (q.aux 9).isNone && (q.aux 14).isNone &&
    (make p root.budget q).isNone && (wrapper p root.budget q).isNone

theorem absent (ok : socketSite p q = true) (before : q.ctrl.ticks < root.budget.steps)
    (depth : b.depth = root.budget.depth) : make p b q = none ∧ wrapper p b q = none := by
  simp only [socketSite,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  constructor
  · cases made : make p b q with
    | none => rfl
    | some d =>
      obtain ⟨_,_,call,_⟩ := (prepared made).source
      rw [(sameMake before call.room depth.symm p d 1).1,ok.1.2] at made
      contradiction
  cases packed : wrapper p b q with
  | none => rfl
  | some x =>
    obtain ⟨_,_,_,_,call,_⟩ := (verified packed).call
    rw [(sameWrapper before call.room depth.symm p x grant).1,ok.2] at packed
    contradiction

theorem socket (ok : socketSite p q = true) (before : q.ctrl.ticks < root.budget.steps)
    (away : q.ctrl.ticks ≠ 38) (depth : a.budget.depth = root.budget.depth)
    (chosen : Relay.Entry.Socket.action p a.oracle worker q = act)
    (supported : act ≠ .fault .limit) :
    (checkedMachine p a worker).dispatch q = (ordinary a.budget q act).action := by
  have no := absent ok before depth
  have extra := absent (b := extraTick a.budget) ok before depth
  have fresh : publication p a.budget q = false := by
    simp [publication,extra.1,extra.2]
  simp only [socketSite,Bool.and_eq_true,Option.isNone_iff_eq_none,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨who,clear⟩,left⟩,right⟩,_⟩,_⟩ := ok
  have low : q.ctrl.ticks ≤ 69 := Nat.le_trans (Nat.le_of_lt before) (by decide)
  have skip : Cycle.extra p a.budget q = none := by
    simp [Cycle.extra,Nat.not_lt_of_ge low,guard]
  have pass : Growth.admission p q = none := by simp [Growth.admission,away,guard]
  have continueAt : Relay.Entry.Socket.action p a.oracle worker q ≠ .fault .limit :=
    fun eq => supported (chosen.symm.trans eq)
  simp only [checkedMachine,machine,driver,no.1,fallback,no.2,checkedTail,classify,who,
    bne_self_eq_false,Bool.false_eq_true,ite_false,fresh,left,right,Option.isSome_none,
    Rounds.workerTail,Echo.choices,Growth.connected,pass,Rounds.service,clear,Bool.false_and,
    Cycle.still skip,Again.same continueAt,chosen]

theorem falls {n : Nat} (short : b.steps < n) : (bound b q n act).action = .fault .limit := by
  cases room : spent Raw.machine b q.ctrl <;> simp [bound,room,short,Decision.action]

theorem covered {n : Nat} (first : q.ctrl.ticks < n) (last : n ≤ b.steps) :
    (bound b q n act).action = act := by
  have early := Nat.lt_of_lt_of_le first last
  have room : spent Raw.machine b q.ctrl = false := by unfold spent;split <;> simp [early]
  simp [bound,room,Nat.not_lt_of_le last,Decision.action]

#print axioms absent
#print axioms socket
#print axioms falls
#print axioms covered
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Clock
