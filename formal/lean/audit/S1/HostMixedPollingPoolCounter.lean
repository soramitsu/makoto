import HostMixedPollingScheduled
import HostTaskRoundCounterFire

/-! The installed driver can add one or load the existing U64 value.
    Classify every dispatch, including the positive-limit polling path
    and all renewable fallback actions. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (time send)
open EchoParent (SetupSpans Spans)
namespace Polling

variable {p : Schema.Program} {f : Func} {m : Mutex.Machine}
    {t r s : Mutex.Table} {v u w child a : Mutex.Start} {st : PoolState emptyObs}
    {i tag : Nat} {act : Mutex.Act}

variable {fd : Int} {cap total : Nat} {body : Raw.Block} {l : Raw.Loop}
    {d : Again.Increment} {k : Option Tasks.TaskId → Mutex.Start}

variable {n minimum slice level : Nat} {worker b : Raw.Budget}
    {o : Heap.Oracle} {service : HostBox.Request emptyObs}

namespace PoolCounter
open Listener.Configured
open Mutex.Accept.Continuous.Duration

def Allowed (act : Mutex.Act) : Prop :=
  Rounds.CounterOp act ∨ ∃ k, act = .atomic 2 3 (.load k)

theorem shutdownOp (hit : shutdown p b v = some act) : Allowed act := by
  cases stopping hit with
  | poll req =>
    rw [req.result]
    exact .inr ⟨_,rfl⟩
  | _ => exact .inl trivial

theorem restoreOp (hit : restore p b v = some act) : Allowed act := by
  cases Listener.Configured.restored hit with
  | failure => exact .inl ⟨rfl,rfl,_,rfl⟩
  | _ => exact .inl trivial

theorem returns (base : Rounds.CellOps p worker m) :
    Allowed ((OptionStep.returning p level minimum slice worker m).dispatch v) := by
  have outside : Allowed ((enable p worker m).dispatch v) := .inl (enableCells base v).2
  have again : Allowed ((Listener.Configured.repeatAt p level minimum slice (enable p worker m)).dispatch v) := by
    cases hit : restore p (time level minimum slice v) v with
    | none => simpa only [Listener.Configured.repeatAt,hit,Option.getD_none] using outside
    | some step => simpa only [Listener.Configured.repeatAt,hit,Option.getD_some] using restoreOp hit
  unfold OptionStep.returning finishAt
  dsimp only
  split
  · cases hit : shutdown p (time level minimum slice v) v with
    | none => exact again
    | some step => exact shutdownOp hit
  exact again

theorem issued (base : Rounds.CellOps p worker m) :
    Allowed ((FirstPair.machineAt p level minimum slice worker m b o).dispatch v) := by
  have other := returns (level := level) (minimum := minimum) (slice := slice) (v := v) base
  simp only [FirstPair.machineAt,OptionStep.route,Constructor.machine,Constructor.driver,
    Constructor.fallback,Listener.Configured.install,Listener.Configured.service]
  repeat' first | exact other | exact .inl trivial | split

abbrev installed (p : Schema.Program) (service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker b : Raw.Budget) (o : Heap.Oracle) :=
  FirstPair.machineAt p level minimum slice worker (Clock.renew p service minimum slice worker) b o

theorem classified (v : Mutex.Start) :
    Allowed ((installed p service level minimum slice worker b o).dispatch v) :=
  issued (Clock.renewRules p service minimum slice worker).cells

#print axioms shutdownOp
#print axioms restoreOp
#print axioms returns
#print axioms issued
#print axioms classified
end PoolCounter
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
