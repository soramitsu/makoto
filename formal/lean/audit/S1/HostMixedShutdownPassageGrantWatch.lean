import HostMixedShutdownPassageGrantCredit

/-! Record the actual value loaded from cell two. From a
    short load until the next retry there must be credit.
    Background worker turns preserve this obligation. -/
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

variable {act : Mutex.Act} {q : Mutex.Start} {x : Int}

def Counted (p : Schema.Program) (j : Signal.Joint) :=
  ∀ f body sp fd cap total v, j.pool.tasks.read 1 = some (.live 10 v) →
    Shutdown.Ready p f body sp v fd cap total →
    ∀ x, j.pool.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩ →
      x < (total : Int) → Credit j

inductive Phase (p : Schema.Program) (f : Func) (body : Raw.Block) (sp : Shutdown.Spans)
    (fd : Int) (cap total : Nat) (j : Signal.Joint) (v : Mutex.Start) : Prop where
  | poll (ready : Shutdown.Ready p f body sp v fd cap total)
  | test {x : Int} (loaded : Shutdown.Loaded p f body sp v fd cap total x)
      (short : x < (total : Int) → Credit j)
  | park (choice : Shutdown.Choice p f body sp v fd cap total false) (credit : Credit j)
  | exit (choice : Shutdown.Choice p f body sp v fd cap total true)

def Watching (p : Schema.Program) (j : Signal.Joint) : Prop :=
  ∃ f body sp fd cap total v, Shutdown.Layout p f body sp ∧
    j.pool.tasks.read 1 = some (.live 10 v) ∧ 38 ≤ v.ctrl.ticks ∧
    Phase p f body sp fd cap total j v

theorem Watching.awake (h : Mode j) (watch : Watching p j) : CanWake j := by
  obtain ⟨_,_,_,fd,cap,total,v,src,live,late,phase⟩ := watch
  intro wait
  by_cases pc : Again.atPC v = 72
  case neg =>
    rw [(h.active live pc).1] at wait
    contradiction
  unfold Again.atPC at pc
  cases phase with
  | poll a => rw [a.ctrl] at pc; exact False.elim ((by decide : 68 ≠ 72) pc)
  | test a _ => rw [a.ctrl] at pc; exact False.elim ((by decide : 69 ≠ 72) pc)
  | exit a => rw [a.ctrl] at pc; exact False.elim ((by decide : 71 ≠ 72) pc)
  | park _ credit => exact credit.blocked h wait

theorem Watching.other (h : Mode j) (paid : Signal.Paid p worker j.pool xs)
    (send : Sends m j) (watch : Watching p j)
    (ev : Signal.Event p worker b m j k u) (off : Signal.slot k ≠ 1) :
    Watching p u := by
  obtain ⟨_,_,_,fd,cap,total,v,src,live,late,phase⟩ := watch
  refine ⟨_,_,_,fd,cap,total,_,src,background live paid.rows.cursor ev off,late,?_⟩
  cases phase with
  | poll ready => exact .poll ready
  | test loaded _ =>
    exact .test loaded (fun _ => backgroundCredit h paid send live
      (.inl (by rw [Again.atPC,loaded.ctrl];rfl)) ev off)
  | park choice _ =>
    exact .park choice (backgroundCredit h paid send live
      (.inr (by rw [Again.atPC,choice.ctrl];rfl)) ev off)
  | exit choice => exact .exit choice

#print axioms Watching.awake
#print axioms Watching.other
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
