import HostMixedPollingLaunch

/-! Reduce both grants to the actual launch branches for all
    input tapes and all finite prefixes of unsuccessful accepts. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Mutex.Accept
open Listener.Configured (install eligible openAt receive send)
open EchoParent (SetupSpans testZero)
variable {p : Schema.Program} {f : Schema.Func}
    {req : HostBox.Request emptyObs} {r : Sample emptyObs} {x : Second emptyObs}
    {q : Plan} {addr : Int} {cap : Nat} {y : Trial emptyObs} {j : Constructor.Request}
    {minimum slice level n : Nat} {worker b : Raw.Budget} {o : Heap.Oracle}
    {a u : Mutex.Start} {t : Mutex.Table} {z : SetupSpans} {m : Mutex.Machine}
    {body : Raw.Block} {fd : Int} {l : Raw.Loop}

namespace Polling
open Listener.Configured.Discovery (Lead stop one ordinary silentStep)
open Listener.Positive (steps)
variable {s : Store} {before after : Raw.Config Raw.Window} {i k : Nat}
    {ad : Raw.Advice} {tail : Raw.Spine Raw.Window} {first : Bool} {xs : List Nat}
open EchoParent (Spans onCode offCode doneCode retryCode acceptOp negative)
open EchoReceive (putOther bitLive bitFree numberLive numberFree)
variable {mark : Spans}
variable {arm1 arm2 inner : Raw.Block} {loc : Schema.Span} {value : Bool} {jSlot : Nat}


variable {hi lo : Schema.Span}
open Listener.Configured.Discovery (Path head)
open Relay.Entry.Suffix (seen)

variable {service : HostBox.Request emptyObs}

def tasks (p : Schema.Program) (req service : HostBox.Request emptyObs)
    (level minimum slice : Nat) (worker : Raw.Budget) (m : Mutex.Machine) : Prop :=
  ∀ r, Ran p req r → ∀ x, Parsed p r x →
    ∀ q addr cap, Context p req r x q addr cap → 0 ≤ descriptor x addr →
      ∀ y, Filled p r x y → Limit.cost r x + Decision.cost y < req.fuel →
        (position r x q y).ticks < req.budget.steps →
        ∀ j, make p req.budget (node req r x q addr y) = some j →
          required p r.parent req service level minimum slice worker m
            (node req r x q addr y) j (code r x q) (descriptor x addr) cap

theorem tasksIff (ok : Capacity.ready p = true) (lower : Minimum.checked p = true)
    (checks : check p = true) (extra : suffix p = true) (wide : 19 ≤ slice) :
    Both.tasks p req service (install p level minimum slice worker m) ↔
      tasks p req service level minimum slice worker m := by
  refine (Response.tasksIff ok lower (by omega : 7 ≤ slice)).trans ?_
  constructor
  · intro safe r ran x parsed q addr cap h pos y fill fuel time j mk
    exact (reduces (level := level) (worker := worker) (minimum := minimum)
      h ok checks extra pos fill mk wide).mp (safe r ran x parsed q addr cap h pos y fill fuel time j mk)
  intro safe r ran x parsed q addr cap h pos y fill fuel time j mk
  exact (reduces h ok checks extra pos fill mk wide).mpr
    (safe r ran x parsed q addr cap h pos y fill fuel time j mk)

#print axioms tasksIff
end Polling
end Reader.Limit.Decision.FirstWrap.Counter.Capacity
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
