import HostMixedShutdownDrainReach
import HostMixedShutdownWorkerDecisionRound

/-! Apply the arbitrary-buffer continuation to the receipt from
    the first parser. At this point the receive round is one and
    the cumulative sent count before this frame is zero. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Worker (IOState)
open Raw.EchoBudget.Guards (Watch)
open EchoReceive (put putOther)
open EchoWriteback (Entry Slots atSlot)
variable {p : Schema.Program} {g f frame sender shift : Func} {b : Raw.Budget}
    {body : EchoStart.Body} {inner : EchoHandoff.Inner} {saved : EchoStart.Saved}
    {j k n u sent acc tick : Nat} {x y got : Int} {xs ys : List Int}
    {h : Calls.State} {s t out : Store} {w z : IOState emptyObs}
    {record : Raw.Full.Value} {sp lo hi : Span} {sites : EchoFrameCall.Spans}
    {view : Watch} {d : Config} {bs : List UInt8}
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup.Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
variable {base : Mutex.Start}
local notation "calls" => base.data.host.calls
local notation "under" => base.ctrl.saved
open Scan (waiting indexed)

theorem writes [Meaning] (src : Source p g b body inner)
    (lock : Lock p g b base x y body 1)
    (layout : Layout p g body sp b x y base) (room : 0 < base.data.host.calls.room)
    (reserved : Finish.Reserved x y s) (reuse : Rounds.Reusable s)
    (read : Read base x y s)
    (out : EchoFrameCall.Decision s (Scan.Decision.store base x s) (Scan.Decision.payload base x) (used base x) (parsedSize base x))
    (fit : typed p g (Scan.Decision.store base x s) = true) :
    Workers.Writes p b base x y body inner s j := by
  intro pos _ sender fn world count record tick receipt _ _ paid
  have same : sender = src.sender := Option.some.inj (fn.symm.trans src.point.call.access.sendFn)
  subst sender
  have start := Scan.Decision.initial read
  have words := Scan.Decision.words read out
  have held : Held x y (used base x) 1 (Scan.Decision.store base x s) :=
    ⟨reserved.decision base,reuse.decision base x,(out.keepOld 6 (by decide)).trans read.rounds,
      by decide,layout.range,words.received,words.first⟩
  have entry : alignedService p g b (cursor under body inner (j+6))
      (data calls (Scan.Decision.store base x s) (Scan.Decision.io base x)) = true := layout.during fit _ _
  have credit : Credit p b (returned under body inner tick) (watch 1 (used base x)) := paid
  exact fromReceipt src layout.who room lock (fun v _ => allSizes src layout.who room lock v)
    held (Rounds.readCharged base x) start.ready pos receipt entry credit

#print axioms writes
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry.Walk.Send.Drain
