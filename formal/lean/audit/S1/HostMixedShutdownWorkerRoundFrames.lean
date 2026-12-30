import HostMixedShutdownWorkerRoundFacts
import HostMixedShutdownWorkerRoundLock
import HostMixedShutdownDrainLaw

/-! The outer induction supplies the lock rule for each enlarged
    prefix. The drain proof handles the positive frame sequence
    under that rule, including completion after a short write. -/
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

def Frames [Meaning] (p : Schema.Program) (f g : Func) (decl : Out)
    (body : EchoStart.Body) (inner : EchoHandoff.Inner) (b : Raw.Budget) (x y : Int) : Prop :=
  ∀ {z q w n}, Transfer p f g decl body b duo x y z q w → 1 < n → n ≤ 1000000 →
    Walk.Send.Drain.Lock p g b w x y body n → Walk.Send.Drain.Reach p g b w x y body inner n

theorem handles [Meaning]
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (bundle : EchoClose.Bundle p g loc body.code ops)
    (layout : Duration.layout p = true) (accepted : EchoClose.accepts p = true)
    (ok : Walk.Exit.checked p = true) (check : Walk.Scan.types p = true)
    (depth : 4 ≤ worker.depth) (frames : Frames p f g decl body inner worker x y) :
    Drain p f g decl body worker x y := by
  intro z q w call a bs index n ticks next positive more _ _ read reserved reuse fit ready future
  have h := Walk.layout call point.worker bundle (by omega)
    (by
      have room := (Walk.Rounds.innerReady (tick := ticks+42) (w := w) (s := next) (x := x) point read.start.ready.fits ready).1
      omega)
  have space : 0 < w.data.host.calls.room := by rw [call.carried.space];omega
  obtain ⟨_,held,aligned,paid,path⟩ := Walk.Rounds.facts (tick := ticks+42) h point check read fit reserved reuse space ready
  have endAt : Walk.Send.Drain.Lock p g worker w x y body (n+1) := by
    intro a io tick stop got sent charged typedAt held free words flag credit next
    exact lockRound call point.worker bundle layout accepted ok depth future charged typedAt held
      free words flag credit next
  exact prefixEval path (frames call (n := n+1) (by omega) (by omega) endAt (j := ticks+45) held read.start aligned paid
    (Walk.Rounds.readCharged w x))

theorem roundsByFrames [Meaning] (call : Transfer p f g decl body worker duo x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (bundle : EchoClose.Bundle p g loc body.code ops)
    (layout : Duration.layout p = true) (accepted : EchoClose.accepts p = true)
    (tested : statusTypes p = true) (types : Walk.extentTypes p = true)
    (ok : Walk.Exit.checked p = true) (check : Walk.Scan.types p = true)
    (depth : 4 ≤ worker.depth) (frames : Frames p f g decl body inner worker x y) :
    More p g worker w body x y :=
  moreRounds call point bundle layout accepted tested types (by omega)
    (handles point bundle layout accepted ok check depth frames) ok

#print axioms handles
#print axioms roundsByFrames
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
