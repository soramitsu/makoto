import HostMixedShutdownJointInterruptRoots

/-! Use the existing Runtime judgment, including the request's own
    heap oracle at the constructor layer and the original caller's
    depth. The host driver and base joint replay agree on the
    resulting task table at every realized cooperative prefix. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Interrupt
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

open Listener.Positive (codes)
open Listener.Configured (time)
variable {x : Raw.Full.Value} {w r : Mutex.Start} {k : Signal.Choice} {now : Nat}

variable {K : Signal.Joint → Prop}

theorem Checks.safe (h : Checks p level minimum slice worker m K)
    (origin : Signal.Origins p worker m) (law : Duration.ListenerRules p worker m)
    (base : K j) (active : Cooperative.Active j.main) (paid : Signal.Paid p worker j.pool xs) :
    Offset.Alone.Safe (driver p level minimum slice worker m) (.running j.pool) :=
  (h.closed origin law).safety origin law (seed base active paid)

abbrev serviceAt (p : Schema.Program) (service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget) :=
  driver p level minimum slice worker (serving p service level minimum slice worker .resuming)

def Test (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) : Prop :=
  match Dispatch.start p req with
  | .ordinary (.success _) => True
  | .ordinary (.rejected why ..) => why = .limit
  | .handoff v => ∃ K, K (Signal.fresh v) ∧ Checks p req.budget.depth minimum slice worker
      (Projection.model p req service minimum slice worker) K

theorem runtime (read : Raw.decodeAll bs = some p) (id : req.fid = 10)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (ok : Test p req service minimum slice worker) :
    Runtime p req (serviceAt p service req.budget.depth minimum slice worker)
      (Dispatch.read bs req) := by
  simp only [Dispatch.read,EchoLock.decodeExact,read]
  unfold Test at ok
  cases result : Dispatch.start p req with
  | ordinary answer =>
    rw [result] at ok
    cases answer <;> exact ok
  | handoff q =>
    rw [result] at ok
    obtain ⟨K,base,h⟩ := ok
    rw [Runtime,id]
    simp only [serviceAt,through]
    exact h.safe installed (rules code entry) base ⟨rfl,rfl,rfl⟩ (Signal.initial p worker q)

theorem replayed (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (check : Test p req service minimum slice worker)
    (hand : Dispatch.start p req = .handoff v)
    (hit : replay p req.budget.depth minimum slice worker
      (Projection.model p req service minimum slice worker) (Signal.fresh v) ks = some (u,n)) :
    let m := Constructor.machine p req.budget req.oracle
      (serviceAt p service req.budget.depth minimum slice worker)
    Tasks.Reachable m (Tasks.initial 10 v) (.running u.pool) ∧
      Offset.Alone.Safe m (.running u.pool) := by
  unfold Test at check
  rw [hand] at check
  obtain ⟨K,base,h⟩ := check
  have paid := Signal.initial p worker v
  have path := simulated installed (rules code entry) paid (h.covered base) hit
  have safe := h.safe installed (rules code entry) base ⟨rfl,rfl,rfl⟩ paid
  simp only [serviceAt,through]
  exact ⟨path,later path safe⟩

#print axioms Checks.safe
#print axioms runtime
#print axioms replayed
end Interrupt
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
