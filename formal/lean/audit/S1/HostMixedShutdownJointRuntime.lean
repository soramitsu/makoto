import HostMixedShutdownJointBoundary
import HostMixedShutdownJointRules
import HostMixedCapacityResumed
import HostMixedRuntime

/-! Keep the same request, allocation oracle, listener depth and
    policy-selected service as the source Runtime. Prefix checks
    certify cooperative responses. Ordinary safety at a pending park
    and absence of ordinary worker faults remain separate obligations. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open HostReserve.VC.Package.Echo.Parent (emptyObs)
variable {p : Schema.Program} {level minimum slice : Nat}
    {worker caller : Raw.Budget} {o : Heap.Oracle} {m : Mutex.Machine}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
variable {j u : Signal.Joint} {n added : Nat} {xs : List Nat} {ks : List Turn}

namespace Projection
open Offset.Alone (Safe)
variable {i tag : Nat} {yes : Bool} {v : Mutex.Start}
    {b : Raw.Budget} {s t : Mutex.Table} {z : PoolState emptyObs}

open HostReserve.VC (actual)
open Offset ServiceRows ServiceRows.Discharged.Binding QuestionText
variable {req service : HostBox.Request emptyObs} {bs observer bytes : List UInt8}
    {doc : Document} {packet : Packet} {ls : List Ukehi.Line} {profile : String}
    {rows : List (List UInt8)} {pick : Profiles.Policy} {extra : Nat} {prior : Drivers}

abbrev model (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) :=
  PoolCounter.installed p service req.budget.depth minimum slice worker req.budget req.oracle

def Pass (p : Schema.Program) (req service : HostBox.Request emptyObs) (minimum slice : Nat)
    (worker : Raw.Budget) :=
  ∀ v, Dispatch.start p req = .handoff v →
    ∀ n, before p req.budget.depth minimum slice worker
      (model p req service minimum slice worker) n (Signal.fresh v) = true

def Remaining (p : Schema.Program) (req service : HostBox.Request emptyObs) (minimum slice : Nat)
    (worker : Raw.Budget) : Prop :=
  match Dispatch.start p req with
  | .ordinary (.success _) => True
  | .ordinary (.rejected why ..) => why = .limit
  | .handoff v =>
    Boundary p req.budget.depth minimum slice worker
      (model p req service minimum slice worker) (Signal.fresh v)

theorem passes (code : Duration.layout p = true) (entry : Duration.clearEntry p = true) :
    Pass p req service minimum slice worker ↔
      ∀ v, Dispatch.start p req = .handoff v →
        AllReady p req.budget.depth minimum slice worker
          (model p req service minimum slice worker) (Signal.fresh v) := by
  refine forall_congr' fun v => forall_congr' fun _ => ?_
  exact unbounded installed (rules code entry) (Signal.initial p worker v)

theorem handoff (id : req.fid = 10) (hit : Dispatch.start p req = .handoff v)
    (all : AllReady p req.budget.depth minimum slice worker
      (model p req service minimum slice worker) (Signal.fresh v)) :
    Runtime p req (serving p service req.budget.depth minimum slice worker .resuming)
      (Dispatch.start p req) ↔ Boundary p req.budget.depth minimum slice worker
        (model p req service minimum slice worker) (Signal.fresh v) := by
  rw [hit,Runtime,id]
  exact exactSafety installed ⟨rfl,rfl,rfl⟩ all

theorem runtime (read : Raw.decodeAll bs = some p) (id : req.fid = 10)
    (code : Duration.layout p = true) (entry : Duration.clearEntry p = true)
    (pass : Pass p req service minimum slice worker) :
    Runtime p req (serving p service req.budget.depth minimum slice worker .resuming)
      (Dispatch.read bs req) ↔ Remaining p req service minimum slice worker := by
  simp only [Dispatch.read,EchoLock.decodeExact,read,Remaining]
  cases hit : Dispatch.start p req with
  | ordinary answer => cases answer <;> exact Iff.rfl
  | handoff v =>
    have atStart := handoff id hit ((passes code entry).mp pass v hit)
    rw [hit] at atStart
    exact atStart

#print axioms passes
#print axioms handoff
#print axioms runtime
end Projection
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
