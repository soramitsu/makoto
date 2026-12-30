import HostMixedShutdownPassageGrantFresh

/-! Instead of testing listener readiness across all replays,
    check the counter when it is loaded and require worker
    notification during the test and park. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Passage.Frontier
open Mutex.Accept
open Listener.Configured (send sent time)
open Listener.Configured.Reply
open Interrupt.Restart (First Front Reached)
variable {f : Func} {body : Raw.Block} {l : Raw.Loop} {fd : Int}
    {cap total n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {w a child : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {setup : EchoParent.SetupSpans} {mark : EchoParent.Spans} {hi lo : Schema.Span}

namespace ListenerSteps
open Listener.Positive (codes)
variable {b : Raw.Budget} {i tag now : Nat} {sp : Shutdown.Spans}
    {s t : Mutex.Table} {yes : Bool}

local notation "system" => PoolCounter.installed p service level minimum slice worker caller o

local notation "budget" => clock level minimum slice j
local notation "answered" => Signal.Tree.answered p worker budget m j 1
local notation "mainOK" => Signal.Tree.answered p worker budget system j 1

open Publication (reader model idle readSetup)
variable {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Decision.Plan} {addr : Int} {y : Trial emptyObs} {job : Constructor.Request}
    {bs : List UInt8}

local notation "configured" => model p req service req.budget.depth minimum slice worker

def Checks (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) (v : Mutex.Start) : Prop :=
  Publication.granted req service v = true →
    ∀ z, readSetup p req v = some z →
    let j := idle (Counter.launch v z.job z.body)
    let m := model p req service req.budget.depth minimum slice worker
    (z.cap = 0 → v.ctrl.ticks + 29 ≤ max minimum (v.ctrl.ticks + 10 + slice)) ∧
    Workers.Grants p req.budget.depth minimum slice worker m j ∧
    Accounting p req.budget.depth minimum slice worker m j

theorem Checks.duties (ok : Publication.checked p worker slice = true)
    (opened : Prepared p req service minimum slice worker v)
    (site : AtTest p req v) (pass : Checks p req service minimum slice worker v) :
    Duties p req service minimum slice worker v := by
  simp only [Publication.checked,checked,Bool.and_eq_true,decide_eq_true_eq] at ok
  have wide : 4 ≤ slice := Nat.le_trans (by decide : 4 ≤ 14) ok.2.1.1.2
  intro yes z slot
  obtain ⟨room,workers,records⟩ := pass yes z slot
  refine ⟨room,workers,?_⟩
  intro ks u added hit
  have state := opened z slot room ks.length
  have start := fresh state rfl (site z slot)
  exact records.credit ok.2.1.2 ok.2.2 wide state start hit

theorem test (source : echo bs = some p)
    (ok : Publication.checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (same : req.budget.depth = service.budget.depth)
    (hit : Dispatch.start p req = .handoff v)
    (pass : Checks p req service minimum slice worker v) :
    Frontier.Test p req service minimum slice worker v := by
  have opened := handoff (minimum := minimum) source ok id args depth same hit
  have site := atTest source ok id args depth hit
  exact sufficient ok opened (initialCell source ok id args depth hit) (pass.duties ok opened site)

theorem verified (source : echo bs = some p)
    (ok : Publication.checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (same : req.budget.depth = service.budget.depth)
    (pass : ∀ v, Dispatch.start p req = .handoff v →
      Checks p req service minimum slice worker v) :
    Runtime p req (Interrupt.serviceAt p service req.budget.depth minimum slice worker)
      (Dispatch.read bs req) :=
  Frontier.runtime source ok id args depth same fun v hit =>
    test source ok id args depth same hit (pass v hit)

#print axioms Checks.duties
#print axioms test
#print axioms verified
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
