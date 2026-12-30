import HostMixedShutdownPassageGrant

/-! Ordinary listener turns are available for every scheduler
    grant. The checked counter cell suffices for both atomic
    actions at slot two, even with a wrapping count. -/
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

theorem offers (h : Mode j) (live : j.pool.tasks.read 1 = some (.live 10 v))
    (away : Again.atPC v ≠ 72)
    (all : ∀ yes, (Signal.select p worker m j.pool 1 10 v yes).isSome = true) :
    answered v = true := by
  obtain ⟨wait,wake,result⟩ := h.active live away
  have ready : Signal.available j 1 v = true := by
    simp [Signal.available,wait,wake,result,away,Again.atPC] at away ⊢
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.all_eq_true.mpr
  intro yes _
  obtain ⟨pool,found⟩ := Option.isSome_iff_exists.mp (all yes)
  simp [Signal.turn,live,ready,found,guard]

theorem moved (h : Mode j) (live : j.pool.tasks.read 1 = some (.live 10 v))
    (away : Again.atPC v ≠ 72) (move : m.dispatch v = .next w) :
    answered v = true := by
  refine offers h live away fun _ => ?_
  rw [Signal.select,move]
  rfl

theorem spawned {back : Post.Task → Mutex.Start}
    (h : Mode j) (live : j.pool.tasks.read 1 = some (.live 10 v))
    (away : Again.atPC v ≠ 72) (spawn : m.dispatch v = .spawn 14 child back) :
    answered v = true := by
  refine offers h live away fun _ => ?_
  rw [Signal.select,spawn]
  rfl

theorem atom (h : Mode j) (live : j.pool.tasks.read 1 = some (.live 10 v))
    (away : Again.atPC v ≠ 72) (valid : PoolCounter.Valid j.pool)
    (request : ∃ op, m.dispatch v = .atomic 2 3 op) :
    answered v = true := by
  obtain ⟨op,dispatch⟩ := request
  obtain ⟨x,slot,_⟩ := valid.cell
  have read := Tasks.Selection.readCell_iff.mpr slot
  refine offers h live away fun _ => ?_
  simp only [Signal.select,dispatch,Tasks.Selection.next,read]
  rfl

theorem poll (h : Mode j) (live : j.pool.tasks.read 1 = some (.live 10 v))
    (valid : PoolCounter.Valid j.pool) (wide : 4 ≤ slice) (src : Shutdown.Layout p f body sp)
    (ready : Shutdown.Ready p f body sp v fd cap total) (late : 38 ≤ v.ctrl.ticks) :
    mainOK v = true := by
  let b := time level minimum slice v
  have room : v.ctrl.ticks < b.steps := by simp only [b,time,Listener.allowance]; omega
  have load := ready.load src room
  exact atom h live (by rw [Again.atPC,ready.ctrl];exact (by decide : 68 ≠ 72)) valid
    ⟨_,ready.dispatch late load worker (Clock.renew p service minimum slice worker) caller o⟩

#print axioms offers
#print axioms moved
#print axioms spawned
#print axioms atom
#print axioms poll
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
