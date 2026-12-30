import HostMixedShutdownWorkerRoundFrames

/-! The initial positive receive and every later receive share
    a single frame rule. The outer induction provides the lock
    continuation, including any intervening writes to the socket. -/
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

def FrameRule (p : Schema.Program) (b : Raw.Budget) : Prop :=
  ∀ [Meaning] {f g decl body x y z q w frame sender sp sites inner loc ops n},
    Transfer p f g decl body b duo x y z q w →
    EchoHandoff.Bridge p g frame sender body sp sites inner →
    EchoClose.Bundle p g loc body.code ops → EchoClose.accepts p = true →
    0 < x → (y = 0 ∨ y = 1) → 0 < n → n ≤ 1000000 →
    Walk.Send.Drain.Lock p g b w x y body n →
    Walk.Send.Drain.Reach p g b w x y body inner n

theorem uniformLock [Meaning] (call : Transfer p f g decl body worker duo x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (bundle : EchoClose.Bundle p g loc body.code ops)
    (layout : Duration.layout p = true) (accepted : EchoClose.accepts p = true)
    (tested : statusTypes p = true) (types : Walk.extentTypes p = true)
    (ok : Walk.Exit.checked p = true) (check : Walk.Scan.types p = true)
    (pos : 0 < x) (waiter : y = 0 ∨ y = 1) (depth : 4 ≤ worker.depth)
    (rule : FrameRule p worker) :
    Walk.Send.Drain.Lock p g worker w x y body 1 := by
  have frames : Frames p f g decl body inner worker x y := by
    intro z q v n atWorker more limit
    exact rule (n := n) atWorker point bundle accepted pos waiter (by omega) limit
  have future : AllAt p f g decl body worker x y 1 := by
    intro z q v atWorker a bs index ticks state paid
    exact roundsByFrames atWorker point bundle layout accepted tested types ok check depth frames
      state (by decide) paid
  intro a io tick stop got sent charged typedAt held free words flag credit next
  exact lockRound call point.worker bundle layout accepted ok depth future charged typedAt held
    free words flag credit next

theorem uniformScans (layout : Duration.layout p = true)
    (tested : statusTypes p = true) (types : Walk.extentTypes p = true)
    (ok : Walk.Exit.checked p = true) (check : Walk.Scan.types p = true)
    (paid : Raw.EchoBudget.checked p = true)
    (rule : FrameRule p Raw.EchoBudget.worker) :
    Scans p Raw.EchoBudget.worker := by
  intro meaning f g decl body x y z q w ran frame sender sp sites inner point loc ops bundle
    accepted pos waiter depth room yes a received read typedAt
  have h := Walk.layout ran.transferred point.worker bundle depth (by omega)
  have space : 0 < w.data.host.calls.room := by
    rw [ran.transferred.carried.space]
    decide
  have reserved := Walk.Finish.received ran.transferred point h tested types pos waiter room yes received
  have reuse := Walk.Rounds.received ran.transferred point h tested types pos waiter room yes received
  have ready := Raw.EchoBudget.Guards.opened paid ran point a
  have facts := Walk.Rounds.facts (tick := 22) (bs := EchoStart.bytes 4096) (index := 0)
    (n := 1) h point check read typedAt reserved reuse space ready
  obtain ⟨_,held,aligned,credit,path⟩ := facts
  have first := uniformLock ran.transferred point bundle layout accepted tested types ok check pos
    waiter (by decide) rule
  exact prefixEval path (rule (n := 1) ran.transferred point bundle accepted pos waiter
    (by decide) (by decide) first (j := 25) held read.start aligned credit (Walk.Rounds.readCharged w x))

#print axioms uniformLock
#print axioms uniformScans
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
