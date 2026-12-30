import HostMixedShutdownDelivered

/-! Every joint step of the installed driver has a checked event, including the source of any worker lock operation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
variable {p : Schema.Program} {f : Func} {body : Raw.Block} {fd x : Int}
    {cap total level minimum slice : Nat} {worker caller b : Raw.Budget}
    {o : Heap.Oracle} {v w a : Mutex.Start} {m base : Mutex.Machine}
    {t s r : Mutex.Table} {out : PoolState emptyObs}

namespace Shutdown.Joint
open Mutex.Accept.Continuous
open Listener.Positive (codes)
variable {j u : Signal.Joint} {k : Signal.Choice} {now : Nat} {z : Spans}
    {yes : Bool} {value : Raw.Full.Value}

open Listener.Configured (shutdown restore finishAt)
open Mutex.Accept.Continuous.Duration (enable enableCells)
variable {service : HostBox.Request emptyObs}

theorem returns (ops : Rounds.CellOps p worker m) :
    Rounds.Origin p worker v ((OptionStep.returning p level minimum slice worker m).dispatch v) := by
  have outside := (enableCells ops v).1
  have again : Rounds.Origin p worker v
      ((Listener.Configured.repeatAt p level minimum slice (enable p worker m)).dispatch v) := by
    cases hit : restore p (time level minimum slice v) v with
    | none => simpa only [Listener.Configured.repeatAt,hit,Option.getD_none] using outside
    | some act =>
      simp only [Listener.Configured.repeatAt,hit,Option.getD_some]
      exact Signal.parentOrigin (.inr hit)
  unfold OptionStep.returning finishAt
  dsimp only
  split
  · cases hit : shutdown p (time level minimum slice v) v with
    | none => exact again
    | some act => exact Signal.parentOrigin (.inl hit)
  exact again

theorem origins (ops : Rounds.CellOps p worker m) :
    Signal.Origins p worker (FirstPair.machineAt p level minimum slice worker m caller o) := by
  intro q
  have prior := returns (level := level) (minimum := minimum) (slice := slice) (v := q) ops
  simp only [FirstPair.machineAt,OptionStep.route,Constructor.machine,Constructor.driver,
    Constructor.fallback,Listener.Configured.install,Listener.Configured.service]
  repeat' first | exact prior | trivial | split

theorem installed :
    Signal.Origins p worker (PoolCounter.installed p service level minimum slice worker caller o) :=
  origins (Clock.renewRules p service minimum slice worker).cells

theorem event (hit : step p level minimum slice worker
    (PoolCounter.installed p service level minimum slice worker caller o) j now k = some u) :
    Signal.Event p worker (clock level minimum slice j)
      (PoolCounter.installed p service level minimum slice worker caller o) j (route j now k) u :=
  moved hit installed

#print axioms origins
#print axioms installed
#print axioms event
end Shutdown.Joint
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
