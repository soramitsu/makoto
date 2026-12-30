import HostMixedShutdownJointPoll
import HostMixedShutdownPassageGrantSelect

/-! The listener at site 72 can wait, consume a permit, or
    resume a delivered wake. Only the genuinely blocked case
    relies on another task for progress. -/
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

theorem park (h : Mode j) (live : j.pool.tasks.read 1 = some (.live 10 v))
    (active : j.main.cancelled = false)
    (pending : Shutdown.Pending p (time level minimum slice v) f body sp v fd cap total) :
    answered v = true := by
  obtain ⟨w,retry⟩ := pending.retry
  have awake := retry.awake
  obtain ⟨id,result,run|⟨_,_,_,⟨off,none,_⟩|⟨ready,sent⟩⟩⟩ := h
  · obtain ⟨wait,wake,_⟩ := run
    have sleep : (Signal.sleep p budget j 0).isSome = true := by
      cases permit : j.main.permit <;>
        simp [Signal.sleep,clock,live,Listener.Positive.sleep,guard,id,result,wait,wake,
          pending.switch,Cooperative.park,active,permit,awake]
    simp [Signal.Tree.answered,sleep]
  · simp [Signal.Tree.answered,Signal.Tree.suspended,off,none,result]
  have resume : (Signal.resume p budget j).isSome = true := by
    simp [Signal.resume,clock,live,Listener.Positive.wake,guard,id,result,ready,sent,awake]
  simp [Signal.Tree.answered,resume]

theorem stopped (h : Mode j) (live : j.pool.tasks.read 1 = some (.live 10 v))
    (away : Again.atPC v ≠ 72)
    (done : Listener.Positive.finish p (time level minimum slice v) v = some (.ret (number 0 .U8)))
    (ret : m.dispatch v = .ret (number 0 .U8)) : answered v = true := by
  have zero : Signal.zero p budget m j = true := Joint.zero live (h.active live away) done ret
  simp [Signal.Tree.answered,zero]

theorem drain (h : Mode j) (live : j.pool.tasks.read 1 = some (.live 10 v))
    (wide : 4 ≤ slice) (done : Drain.Settled p j) : mainOK v = true := by
  obtain ⟨valid,f,body,sp,fd,cap,total,i,src,active,w,read,late,phase⟩ := done
  cases Option.some.inj (read.symm.trans live)
  let b := time level minimum slice v
  let base := Clock.renew p service minimum slice worker
  have paid : v.ctrl.ticks+4 ≤ b.steps := by simp only [b,time,Listener.allowance]; omega
  cases phase with
  | poll ready => exact poll h live valid wide src ready late
  | test loaded =>
    obtain ⟨w,hit,_⟩ := loaded.compare src (by omega : v.ctrl.ticks+2 ≤ b.steps)
    exact moved h live (by rw [Again.atPC,loaded.ctrl];exact (by decide : 69 ≠ 72))
      (loaded.dispatch late hit worker base caller o)
  | park choice => exact park h live active (choice.pending src (by omega : v.ctrl.ticks+3 ≤ b.steps))
  | exit choice =>
    have endAt := choice.finish src paid
    exact stopped h live (by rw [Again.atPC,choice.ctrl];exact (by decide : 71 ≠ 72))
      endAt (choice.dispatch late endAt worker base caller o)

#print axioms park
#print axioms stopped
#print axioms drain
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
