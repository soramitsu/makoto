import HostMixedShutdownWorkerRoundTail

/-! Carry a proof for the successor count through any later tape.
    Only a positive read can invoke the drain continuation. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

namespace Workers
open Mutex.Accept
open Duration.SharedEntry (Retirement)
variable {i tag n added : Nat} {j u : Signal.Joint} {k : Signal.Choice}
    {q w c : Mutex.Start} {xs : List Nat} {ks : List Turn}
    {r t : Mutex.Table} {d : Raw.Budget} {y : Int}

open Duration.SharedEntry
variable {f g frame sender : Func} {decl : Out} {body : EchoStart.Body}
    {sp : Span} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {loc : Nat → Span} {ops : EchoCounter.Site → Stmt} {x : Int} {z : Mutex.Start}



variable {a : Store} {ticks : Nat}

variable {bs : Host.Bytes} {index : Nat}
open Walk.Rounds (reentry)

def AllAt [Meaning] (p : Schema.Program) (f g : Func) (decl : Out)
    (body : EchoStart.Body) (b : Raw.Budget) (x y : Int) (n : Nat) : Prop :=
  ∀ {z q w}, Transfer p f g decl body b duo x y z q w →
    ∀ {a bs index ticks}, Walk.Rounds.State p g x y a bs index n →
      Raw.EchoBudget.Guards.Ready p b (roundWatch n) (Walk.Exit.locked w x body a ticks) →
      evaluate p b y (Walk.Exit.nextRound w x body a ticks) = true

def Drain [Meaning] (p : Schema.Program) (f g : Func) (decl : Out)
    (body : EchoStart.Body) (b : Raw.Budget) (x y : Int) : Prop :=
  ∀ {z q w}, Transfer p f g decl body b duo x y z q w →
    ∀ {a bs index n ticks next}, 0 < n → n < 1000000 → index < 4096 →
      Walk.Rounds.State p g x y a bs index (n+1) →
      EchoHandoff.Opened a next x bs index (n+1) (Walk.Rounds.response w x bs index) →
      Walk.Finish.Reserved x y next → Walk.Rounds.Reusable next → typed p g next = true →
      Raw.EchoBudget.Guards.Ready p b (roundWatch (n+1)) (reentry w x body next ticks) →
      AllAt p f g decl body b x y (n+1) →
      evaluate p b y (reentry w x body next ticks) = true

theorem readAgain [Meaning] (call : Transfer p f g decl body worker duo x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (bundle : EchoClose.Bundle p g loc body.code ops)
    (layout : Duration.layout p = true) (accepted : EchoClose.accepts p = true)
    (tested : statusTypes p = true) (types : Walk.extentTypes p = true)
    (depth : 1 < worker.depth)
    (drain : Drain p f g decl body worker x y)
    (positive : 0 < n) (more : n < 1000000) (less : index < 4096)
    (s : Walk.Rounds.State p g x y a bs index (n+1))
    (room : ticks+54 ≤ worker.steps)
    (ready : ∀ next, Raw.EchoBudget.Guards.Ready p worker (roundWatch (n+1))
      (reentry (Walk.Rounds.later w x a) x body next ticks))
    (future : AllAt p f g decl body worker x y (n+1)) :
    evaluate p worker y (Walk.Rounds.atRead w x body a ticks) = true := by
  let v := Walk.Rounds.later w x a
  obtain ⟨_,newCall⟩ := Walk.Rounds.refresh call point.worker (by omega) depth (Duration.SharedEntry.after w x a)
  have h : Walk.Layout p g body sp worker x y v :=
    Walk.layout newCall point.worker bundle depth (by omega)
  have eff := Walk.Rounds.effects h tested s
  by_cases no : (Walk.Rounds.response v x bs index).status ≤ 0
  · exact finishReply newCall point.worker bundle layout accepted h s depth eff no room
  have yes := Int.not_le.mp no
  have done := Walk.Rounds.counted h point s eff types yes
  have reset := h.reset point done.clear done.typedGot
  have granted := Walk.Rounds.activated h point s eff done reset yes
  obtain ⟨reserved,usable⟩ := Walk.Rounds.held s v
  exact prefixEval (Walk.Rounds.stepBridge h point s eff done reset yes room)
    (drain newCall positive more less s granted reserved usable reset.typedStop (ready _) future)

#print axioms readAgain
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
