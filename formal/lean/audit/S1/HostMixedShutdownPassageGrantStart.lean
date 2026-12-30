import HostMixedShutdownPassageGrantReady

/-! Reading the published setup fixes the counter cell,
    listener and caller. Derive every finite listener prefix
    from this data even for an uncapped host tape. -/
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

def Prepared (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (minimum slice : Nat) (worker : Raw.Budget) (v : Mutex.Start) : Prop :=
  ∀ z, readSetup p req v = some z →
    (z.cap = 0 → v.ctrl.ticks + 29 ≤ max minimum (v.ctrl.ticks + 10 + slice)) →
    ∀ n, ListenerState p worker (model p req service req.budget.depth minimum slice worker)
      (idle (Counter.launch v z.job z.body)) n

theorem prepare (ctx : Context p (reader req) r x q addr cap)
    (source : checked p worker slice = true) (lower : Minimum.checked p = true)
    (id : req.fid = 10) (depth : req.budget.depth = service.budget.depth)
    (good : 0 ≤ descriptor x addr) (filled : Filled p r x y)
    (time : (position r x q y).ticks < req.budget.steps) :
    Prepared p req service minimum slice worker (Publication.listener req r x q addr y) := by
  intro z slot room n
  let v := Publication.listener req r x q addr y
  obtain ⟨job,mk,_⟩ := Publication.opening (level := req.budget.depth)
    (minimum := minimum) ctx source lower id depth good filled time
  cases Option.some.inj (slot.symm.trans (Publication.readSlots ctx source mk))
  let body := Decision.code r x q
  let j := idle (Counter.launch v job body)
  let a := Counter.parentAt v job body
  have live : j.pool.tasks.read 1 = some (.live 10 a) := rfl
  have paid : Signal.Paid p worker j.pool [] := Passage.paid v job body
  have valid : PoolCounter.Valid j.pool := ⟨0,PoolCounter.initial _ _ _⟩
  refine ⟨⟨rfl,rfl,.inl ⟨rfl,rfl,rfl⟩⟩,rfl,⟨_,paid⟩,valid,.inr ⟨_,live,?_⟩⟩
  have ticks : v.ctrl.ticks = (position r x q y).ticks := by
    unfold v Publication.listener
    split <;> rfl
  change cap = 0 → v.ctrl.ticks + 29 ≤ max minimum (v.ctrl.ticks + 10 + slice) at room
  rw [ticks] at room
  change Prefix p configured
    (parentAt (Publication.listener req r x q addr y) job (Decision.code r x q)) (n+1)
  by_cases two : req.budget.depth = 2
  · simp only [reader,Publication.listener,if_pos two] at ctx mk ⊢
    exact afterLower ctx source lower good filled two mk room (n+1)
  simp only [reader,Publication.listener,if_neg two] at ctx mk ⊢
  exact afterSetup ctx source lower good filled mk room (n+1)

theorem handoff (source : echo bs = some p)
    (ok : Publication.checked p worker slice = true)
    (id : req.fid = 10) (args : req.args = []) (depth : 1 < req.budget.depth)
    (same : req.budget.depth = service.budget.depth)
    (hit : Dispatch.start p req = .handoff v) :
    Prepared p req service minimum slice worker v := by
  simp only [Publication.checked,Bool.and_eq_true] at ok
  have start : TracePrefix.Covers (Prepared p req service minimum slice worker)
      (Dispatch.start p req) := by
    apply TracePrefix.start source ok.1.1 id args depth
    intro r x q addr cap ctx good y filled _ time _
    exact prepare ctx ok.2 ok.1.2 id same good filled time
  rw [hit] at start
  exact start

#print axioms prepare
#print axioms handoff
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
