import HostGrantedGeneralStable

/-! The projected ledger reads its two decisions from whichever
    source actually paid for each turn. No unused caller or service
    answer is required. The suffix needs no startup trace check. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Mutex.Accept.Continuous
open Mutex.Accept
open Passage.Frontier.ListenerSteps
open Publication (reader readSetup)
variable {p : Schema.Program} {level minimum slice : Nat} {worker : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service req : HostBox.Request emptyObs}
    {r : Sample emptyObs} {x : Second emptyObs} {q : Decision.Plan} {addr : Int}
    {y : Trial emptyObs} {job : Constructor.Request} {bs : List UInt8}

namespace Passage.Frontier.ListenerSteps.Balance.Handles

namespace Metered

open Projected.Grant
open Raw.Full.SharedHeap.Schedule Raw.Full.SharedHeap.Schedule.Lifetime
variable {s t u : Mutex.Table} {n : Nat} {z : Raw.Full.Value} {body : Raw.Block}

local notation "model" => Publication.model p req service req.budget.depth minimum slice worker
local notation "real" => Workers.Frames.system p service req.budget.depth minimum slice worker req.budget req.oracle



def answers (req service : HostBox.Request emptyObs) (v : Mutex.Start) : Heap.Oracle
  | 0 => Counter.Both.allows req service v.ctrl.ticks 1 0
  | 1 => Counter.Both.allows req service v.ctrl.ticks 6 1
  | _ => false

theorem paid (gate : admitted p req service v = true) :
    Projected.Grant.Both (answers req service v) :=
  Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gate).1

def Ledger (m : Mutex.Machine) (o : Heap.Oracle) (s t : Mutex.Table) :=
  let extra := t.tasks.next-2
  let a := Family.ledger extra []
  let z := Family.ledger extra (Family.workers t)
  Sweep.applyAll o (Projected.Grant.fresh extra) Family.installs = some a ∧
    Family.Lift m o s a t z ∧ SharedHeap.Kept a z ∧
    Payload.Holds Projected.Grant.policy.view Projected.Grant.policy.read z t ∧
    z.data.next = 2 ∧ z.data.stock = [] ∧ z.data.store.retired = [] ∧
    ∀ order, order.Perm z.roots → ∃ u, Sweep.run z order = some u ∧
      Sweep.Closed z u ∧ SharedHeap.Balance z u
        (Payload.Inventory.inspect Projected.Grant.policy.view Projected.Grant.policy.read t) []

theorem ledgerAt (stable : Family.Stable m s) (known : Family.Recorded s)
    (size : s.tasks.next = 2) (path : Tasks.Reachable m (.running s) (.running t))
    (both : Projected.Grant.Both o) : Ledger m o s t := by
  have route := Family.ready known stable path
  obtain ⟨lifted,kept,owns,_⟩ :=
    Family.account route size (by omega : t.tasks.next ≤ t.tasks.next-2+2) o
  exact ⟨Family.install _ both,lifted,kept,owns,rfl,rfl,rfl,fun _ order => Sweep.drain owns order⟩

def Controlled (m : Mutex.Machine) (o : Heap.Oracle) (v : Mutex.Start) :=
  (∀ z, ¬ Tasks.Reachable m (Tasks.initial 10 v) (.exit z)) ∧
  ∃ s, Tasks.Reachable m (Tasks.initial 10 v) (.running s) ∧ s.tasks.next = 2 ∧
    Family.Stable m s ∧ ∀ t, Tasks.Reachable m (.running s) (.running t) → Ledger m o s t

theorem Open.control (words : ListenerFrames.check p = true)
    (workers : Wrappers.Exact real v)
    (gate : admitted p req service v = true)
    (h : Open p req service minimum slice worker v) :
    Controlled real (answers req service v) v := by
  refine ⟨fun _ => h.noExit words,?_⟩
  obtain ⟨job,body,path,ready⟩ := h
  have run : Tasks.Reachable real (Tasks.initial 10 v) (.running (Counter.launch v job body)) :=
    actual Joint.installed path
  have known := Tasks.Selection.Terminal.Search.bounded
    (m := real) (t := 10) (q := v) (out := .running (Counter.launch v job body)) run
  have stable := active words workers path ready
  exact ⟨_,run,rfl,stable,fun _ route => ledgerAt stable known rfl route (paid gate)⟩

#print axioms paid
#print axioms ledgerAt
#print axioms Open.control

end Metered
end Passage.Frontier.ListenerSteps.Balance.Handles
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
