import HostWorkerTurns
import HostTaskClockWorkerSite
import HostTaskRetryWrapped

/-! Separate worker and listener clocks for any reached worker state.
    The site test uses the first budget at which a constructor can
    issue. It therefore excludes that site at all entry deadlines. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open WorkerTurn (Config Mem)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {q v : Start} {m : Mutex.Machine}
    {r t u : Table} {i tag j n : Nat}

open Constructor Entry Dispatch.Rules.Levels Coverage
variable {a : HostBox.Request emptyObs} {worker : Raw.Budget} {depth : Nat}

def firstRoom (depth : Nat) (q : Start) : Raw.Budget := ⟨q.ctrl.ticks+1,depth⟩

def site (p : Schema.Program) (depth : Nat) (q : Start) : Bool :=
  q.ctrl.live.fid == 7 && q.ctrl.ticks != 0 && (q.aux 1).isSome &&
    (q.aux 9).isNone && (q.aux 14).isNone && !sharedCopy q &&
    (Constructor.make p (firstRoom depth q) q).isNone && (wrapper p (firstRoom depth q) q).isNone

theorem absent (atSite : site p depth q = true) (same : b.depth = depth) :
    Constructor.make p b q = none ∧ wrapper p b q = none := by
  simp only [site,Bool.and_eq_true,Option.isNone_iff_eq_none] at atSite
  have before : q.ctrl.ticks < (firstRoom depth q).steps := Nat.lt_succ_self _
  constructor
  · cases made : Constructor.make p b q with
    | none => rfl
    | some d =>
      obtain ⟨_,_,call,_⟩ := (Constructor.prepared made).source
      rw [(Clock.sameMake before call.room same.symm p d 1).1,atSite.1.2] at made
      contradiction
  cases packed : wrapper p b q with
  | none => rfl
  | some x =>
    obtain ⟨_,_,_,_,call,_⟩ := (verified packed).call
    rw [(Clock.sameWrapper before call.room same.symm p x grant).1,atSite.2] at packed
    contradiction

theorem localAction (p : Schema.Program) (b : Raw.Budget) (q : Start) :
    Continuous.Rounds.action p b q ≠ .fault .limit := by
  unfold Continuous.Rounds.action
  split
  · unfold dispatch
    split <;> simp
  · split <;> simp
  · split <;> simp
  simp

theorem checked (atSite : site p depth q = true) (same : a.budget.depth = depth)
    (worker : Raw.Budget) :
    (Clock.checkedMachine p a worker).dispatch q = Continuous.Rounds.action p worker q := by
  have no := absent atSite same
  simp only [site,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    Option.isNone_iff_eq_none] at atSite
  obtain ⟨⟨⟨⟨⟨⟨⟨fid,time⟩,held⟩,left⟩,right⟩,_⟩,_⟩,_⟩ := atSite
  have held' : (q.aux 1).isNone = false := by simp [← Option.not_isSome,held]
  have skip : Cycle.extra p a.budget q = none := by simp [Cycle.extra,held',guard]
  have pass : Growth.admission p q = none := by simp [Growth.admission,fid,guard]
  have proceed : Relay.Entry.Socket.action p a.oracle worker q = Continuous.Rounds.action p worker q := by
    simp [Relay.Entry.Socket.action,time,held]
  have more : Relay.Entry.Socket.action p a.oracle worker q ≠ .fault .limit :=
    fun eq => localAction p worker q (proceed.symm.trans eq)
  simp only [Clock.checkedMachine,Constructor.machine,Constructor.driver,no.1,
    Constructor.fallback,no.2,
    Clock.unchanged (show q.ctrl.live.fid ≠ 10 by rw [fid];decide),Dispatch.Rules.Levels.Rounds.workerTail,
    Echo.choices,left,right,Option.isSome_none,Bool.false_eq_true,ite_false,Growth.connected,
    pass,Dispatch.Rules.Levels.Rounds.service,held,show (q.ctrl.ticks == 0) = false by simp [time],Bool.and_false,
    Cycle.still skip]
  exact (Again.same more).trans proceed

#print axioms absent
#print axioms localAction
#print axioms checked

/-! The listener, current allocation oracle and outer clock may vary.
    None changes a dispatch at a confirmed worker site. -/
theorem skipped (atSite : site p depth q = true) (k n s : Nat) (m : Mutex.Machine) :
    (Listener.listener p k n s m).dispatch q = m.dispatch q := by
  simp only [site,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at atSite
  obtain ⟨⟨⟨⟨⟨⟨⟨fid,_⟩,_⟩,_⟩,_⟩,copy⟩,_⟩,_⟩ := atSite
  have miss : Listener.sample p k q = none := by
    cases hit : Listener.sample p k q with
    | none => rfl
    | some answer =>
      obtain ⟨again,y,x⟩ := answer
      have yes := (Listener.sampled hit).start
      simp [Listener.ready,fid] at yes
  rw [Listener.listener,Listener.original q (.inr miss)]
  simp [Listener.offer,copy]

def service (p : Schema.Program) (a : HostBox.Request emptyObs) (minimum slice : Nat)
    (worker : Raw.Budget) (i : Nat) (o : Heap.Oracle) :=
  Constructor.machine p (recap a i).budget o
    (Listener.listener p 3 minimum slice (Clock.renew p a minimum slice worker))

theorem direct (atSite : site p a.budget.depth q = true) (worker : Raw.Budget)
    (i minimum slice : Nat) (o : Heap.Oracle) :
    (service p a minimum slice worker i o).dispatch q = Continuous.Rounds.action p worker q := by
  have no := absent (b := (recap a i).budget) atSite rfl
  have chosen : (Clock.renew p a minimum slice worker).dispatch q =
      Continuous.Rounds.action p worker q :=
    checked (a := recap a (Clock.allowedUntil minimum slice q)) atSite rfl worker
  simp only [service,Constructor.machine,Constructor.driver,Constructor.fallback,
    no.1,no.2,skipped atSite,chosen]

#print axioms skipped
#print axioms direct

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration
