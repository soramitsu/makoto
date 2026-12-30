import HostTaskRoundLockLog

/-! Supply the lock choice from actual callback evaluation
    against the current table. Recompute the selected plan from the
    worker cursor. No claimed result or callback clock is an input. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat} {edge : Link}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Tasks.Selection (fork readCell readCell_iff)
open Cycle (Stamp)
variable {m : Mutex.Machine} {r t u : Mutex.Table} {yes charge : Bool}
    {q w : Mutex.Start} {s : Stamp} {misses : Nat}

open EchoLock (stats statsValue)
open EchoLock.Record (Word word recValue top)
open Mutex.Accept
variable {a : HostBox.Request emptyObs} {o : Heap.Oracle} {act : Mutex.Act}
    {worker : Raw.Budget} {id tag : Nat} {rx tx x y : Int} {d : Continuous.Lock}
    {call : Tasks.Lock Mutex.Start Raw.Full.Value Raw.Full.Fault}

open Tasks.Selection (Choice Admitted)

def lockAnswer (p : Schema.Program) (worker : Raw.Budget) (r : Mutex.Table) (q : Mutex.Start) :
    Option (Choice Raw.Full.Value) := do
  let .lock n ← Continuous.locate p worker q | none
  let d ← Continuous.inspect p worker n q
  let old ← readCell r d.request.id .mutex 2
  let .ok (v,receipt) := Continuous.pay p (Mutex.Accept.Nested.After.PostCount.allowance worker d.node) d.request old | none
  return {lock := some (fun _ => false,v,receipt)}

theorem lockAdmitted {choice : Choice Raw.Full.Value}
    (origin : Origin p worker q (.withLock id tag call))
    (ok : lockAnswer p worker r q = some choice) :
    Admitted r choice (.withLock id tag call) := by
  obtain ⟨n,d,inspected,rfl,rfl,rfl,plan⟩ := origin
  simp only [lockAnswer,plan,Option.bind_eq_bind,Option.bind_some,inspected] at ok
  obtain ⟨old,found,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i v receipt paid
  cases ok
  exact ⟨old,fun _ => false,v,receipt,readCell_iff.mp found,rfl,paid⟩

def payWorker (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (r : Mutex.Table) (i : Nat) : Option Mutex.Table := do
  guard (i != 1)
  let some (.live tag q) := r.tasks.read i | none
  match m.dispatch q with
  | .withLock id ty call =>
    let choice ← lockAnswer p worker r q
    Tasks.Selection.next m r i tag choice (.withLock id ty call)
  | _ => selectWorker m r i

theorem workerPaid (ops : CellOps p worker m) (ok : payWorker p worker m r i = some t) :
    WorkerMove m r t i := by
  simp only [payWorker,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,bne_iff_ne] at ok
  obtain ⟨_,ne,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i tag q live
  split at ok
  · rename_i id ty call eq
    obtain ⟨choice,paid,hit⟩ := Option.bind_eq_some_iff.mp ok
    have origin := (ops q).1
    rw [eq] at origin
    apply workerMove ne live
    · rw [eq];trivial
    rw [eq]
    exact Tasks.Selection.fires (lockAdmitted origin paid) hit
  · exact selectedWorker ok


#print axioms lockAdmitted
#print axioms workerPaid
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
