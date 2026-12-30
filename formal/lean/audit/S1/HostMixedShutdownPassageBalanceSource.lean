import HostMixedShutdownPassageBalanceStart

/-! Worker postconditions at the granted forks suffice.
    There are no separate live-worker, silent-return, counter,
    listener-readiness or finite-horizon assumptions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

namespace Balance
open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x₀ : Second emptyObs}
    {plan : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8} {due : List Nat} {count : Nat} {flag : Bool}

variable {x : Second emptyObs} {q : Decision.Plan}
local notation "configured" => model p req service req.budget.depth minimum slice worker

def Needed (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) (v : Mutex.Start) : Prop :=
  Publication.granted req service v = true →
    ∀ z, readSetup p req v = some z →
    (z.cap = 0 → v.ctrl.ticks + 29 ≤ max minimum (v.ctrl.ticks + 10 + slice)) ∧
    Successful p req.budget.depth minimum slice worker
      (model p req service req.budget.depth minimum slice worker)
      (idle (Counter.launch v z.job z.body))

theorem Needed.checks (ok : Publication.checked p worker slice = true)
    (start : Opened p req service minimum slice worker v)
    (pass : Needed p req service minimum slice worker v) :
    Checks p req service minimum slice worker v := by
  simp only [Publication.checked,checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  have wide : 4 ≤ slice := Nat.le_trans (by decide : 4 ≤ 14) ok.2.1.1.2
  intro yes z slot
  obtain ⟨room,records⟩ := pass yes z slot
  exact ⟨room,(start z slot room).accounts (rules ok.2.1.2 ok.2.2) wide records⟩

theorem verified (source : echo bs = some p)
    (ok : Publication.checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (same : req.budget.depth = service.budget.depth)
    (hit : Dispatch.start p req = .handoff v)
    (pass : Needed p req service minimum slice worker v) :
    Frontier.Test p req service minimum slice worker v := by
  have start := opened (minimum := minimum) source ok id args depth same hit
  exact ListenerSteps.test source ok id args depth same hit (pass.checks ok start)

theorem runtime (source : echo bs = some p)
    (ok : Publication.checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (same : req.budget.depth = service.budget.depth)
    (pass : ∀ v, Dispatch.start p req = .handoff v →
      Needed p req service minimum slice worker v) :
    Runtime p req (Interrupt.serviceAt p service req.budget.depth minimum slice worker)
      (Dispatch.read bs req) :=
  Frontier.runtime source ok id args depth same fun v hit =>
    verified source ok id args depth same hit (pass v hit)

#print axioms Needed.checks
#print axioms verified
#print axioms runtime
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
