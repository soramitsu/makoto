import HostMixedShutdownPassageGrantLoad

/-! The park operation either keeps its unspent credit while
    blocked or consumes a permit and jumps to a new poll. A
    delivered wake follows the same checked retry path. -/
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

theorem Phase.original (h : Phase p f body sp fd cap total j v) :
    ∃ i, Drain.Phase p f body sp fd cap total v i := by
  cases h with
  | poll ready => exact ⟨_,.poll ready⟩
  | test loaded _ => exact ⟨_,.test loaded⟩
  | park choice _ => exact ⟨_,.park choice⟩
  | exit choice => exact ⟨_,.exit choice⟩

theorem Watching.sleep (watch : Watching p j) (alive : j.main.cancelled = false)
    (wide : 4 ≤ slice) (hit : Signal.sleep p budget j now = some u) :
    Watching p u := by
  obtain ⟨f,body,sp,fd,cap,total,v,src,live,late,phase⟩ := watch
  let b := time level minimum slice v
  have paid : v.ctrl.ticks+3 ≤ b.steps := by simp only [b,time,Listener.allowance]; omega
  have pc := (Interrupt.fromSleep live hit).2
  unfold Again.atPC at pc
  cases phase with
  | poll a => rw [a.ctrl] at pc; exact False.elim ((by decide : 68 ≠ 72) pc)
  | test a _ => rw [a.ctrl] at pc; exact False.elim ((by decide : 69 ≠ 72) pc)
  | exit a => rw [a.ctrl] at pc; exact False.elim ((by decide : 71 ≠ 72) pc)
  | park choice credit =>
    simp only [Signal.sleep,clock,live] at hit
    obtain ⟨⟨status,op⟩,slept,result⟩ := Option.bind_eq_some_iff.mp hit
    simp only [Listener.Positive.sleep,Option.bind_eq_bind,Option.bind_eq_some_iff] at slept
    obtain ⟨_,_,_,_,reply⟩ := slept
    cases permit : j.main.permit with
    | false =>
      simp [Cooperative.park,alive,permit] at reply
      obtain ⟨rfl,rfl⟩ := reply
      cases result
      unfold Credit at credit
      rw [permit] at credit
      exact ⟨_,_,_,_,_,_,_,src,live,late,.park choice credit⟩
    | true =>
      simp [Cooperative.park,alive,permit,Option.bind_eq_some_iff] at reply
      obtain ⟨w,ok,rfl,rfl⟩ := reply
      cases result
      have stage := Drain.Phase.park choice
      obtain ⟨_,again,tick⟩ := stage.retry src paid ok
      cases again with
      | poll ready => exact ⟨_,_,_,_,_,_,w,src,rfl,by omega,.poll ready⟩

theorem Watching.wake (watch : Watching p j)
    (wide : 4 ≤ slice) (hit : Signal.resume p budget j = some u) : Watching p u := by
  obtain ⟨f,body,sp,fd,cap,total,v,src,live,late,phase⟩ := watch
  obtain ⟨_,stage⟩ := phase.original
  let b := time level minimum slice v
  have paid : v.ctrl.ticks+3 ≤ b.steps := by simp only [b,time,Listener.allowance]; omega
  simp only [Signal.resume,clock,live,Listener.Positive.wake,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at hit
  obtain ⟨_,_,⟨_,_,_,_,w,ok,rfl,rfl⟩,rfl⟩ := hit
  obtain ⟨_,again,tick⟩ := stage.retry src paid ok
  cases again with
  | poll ready => exact ⟨_,_,_,_,_,_,w,src,rfl,by omega,.poll ready⟩

#print axioms Phase.original
#print axioms Watching.sleep
#print axioms Watching.wake
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
