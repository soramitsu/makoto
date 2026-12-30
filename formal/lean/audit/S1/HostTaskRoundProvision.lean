import HostTaskRoundLockStep

/-! Choose a worker budget at launch. Recheck the closure and
    execute the decoded call at that budget with its original tape.
    No existing live worker is rewritten between selections. -/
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

def provision (p : Schema.Program) (worker : Raw.Budget) (q : Mutex.Start) :
    Option Mutex.Start := do
  let _ ← Relay.Entry.Socket.enter p q
  Child.enter p worker (Continuous.beginWorker worker q q.data.host.tape)

def service (p : Schema.Program) (a : HostBox.Request emptyObs) (worker : Raw.Budget) :
    Mutex.Machine :=
  let base := Cycle.driver p a.oracle a.budget worker
  {base with dispatch := fun q =>
    if (q.aux 1).isSome && q.ctrl.ticks == 0 then
      match provision p worker q with
      | some w => .next w
      | none => .fault .invalid
    else base.dispatch q}

def workerTail (p : Schema.Program) (a : HostBox.Request emptyObs) (worker : Raw.Budget) :=
  Echo.choices p (Growth.connected p (service p a worker))

abbrev scheduled (p : Schema.Program) (a : HostBox.Request emptyObs) (worker : Raw.Budget) :=
  machine p a.budget a.oracle (workerTail p a worker)

theorem provisioned (ok : provision p worker q = some w) :
    (∃ z, Relay.Entry.Socket.enter p q = some z) ∧
    Child.enter p worker (Continuous.beginWorker worker q q.data.host.tape) = some w := by
  obtain ⟨z,valid,entered⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨⟨z,valid⟩,entered⟩

def CellOps (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine) : Prop :=
  ∀ q, Origin p worker q (m.dispatch q) ∧ CounterOp (m.dispatch q)

theorem original : CellOps p root.budget (fullDriver p a) :=
  fun _ => ⟨dispatchOrigin,dispatchCounter⟩

theorem scheduledOps : CellOps p worker (scheduled p a worker) := by
  intro q
  have chosen (kind : Tasks.Kind) :
      Origin p worker q (Mutex.choose p q kind) ∧ CounterOp (Mutex.choose p q kind) := by
    unfold Mutex.choose
    split <;> exact ⟨trivial,trivial⟩
  simp only [scheduled,machine,driver,fallback,workerTail,Echo.choices,Growth.connected,service]
  split
  · exact ⟨trivial,trivial⟩
  split
  · exact ⟨trivial,trivial⟩
  split
  · exact chosen _
  split
  · exact chosen _
  split
  · exact ⟨trivial,trivial⟩
  split
  · split <;> exact ⟨trivial,trivial⟩
  exact ⟨cycleOrigin,cycleCounter⟩


#print axioms provisioned
#print axioms original
#print axioms scheduledOps
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
