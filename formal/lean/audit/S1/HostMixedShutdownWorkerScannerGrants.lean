import HostMixedShutdownWorkerScannerCases
import HostMixedShutdownWorkerForwardGrants

/-! A parser clock proof and a return-site route suffice for every
    reached positive grant. The scheduler and receipt are unchanged. -/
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

variable {bs : List UInt8}

def AtParser (p : Schema.Program) (worker : Raw.Budget)
    (claim : Func → Positive.Suspended → Mutex.Start → Int → Int → EchoStart.Body →
      EchoHandoff.Inner → Store → Prop) : Prop :=
  ∀ [Meaning] {f g decl body x y z q w},
    Duration.SharedEntry.Prefix p f g decl body worker x y z q w →
    ∀ {frame sender sp sites inner}, EchoHandoff.Bridge p g frame sender body sp sites inner →
    ∀ {loc ops}, EchoClose.Bundle p g loc body.code ops → EchoClose.accepts p = true →
    0 < x → (y = 0 ∨ y = 1) → 2 < worker.depth → 27 ≤ worker.steps →
    0 < (Duration.SharedEntry.reply w x).status →
    ∀ a, Duration.SharedEntry.receive p worker q = some (false,Duration.SharedEntry.opened w body x a) →
      EchoHandoff.Opened (EchoStart.initialized x y) a x (EchoStart.bytes 4096) 0 1 (Duration.SharedEntry.reply w x) →
      typed p g a = true →
      ∀ code, frame.body = some code →
      let r := frameState w x body inner frame code a
      ParserEntry p worker w x y body frame inner code a r → claim g r w x y body inner a

def ParserRooms (p : Schema.Program) (worker : Raw.Budget) :=
  AtParser p worker (fun g r _ _ _ _ _ _ => Walk.Scan.Room p g worker r)

def Returns (p : Schema.Program) (worker : Raw.Budget) :=
  AtParser p worker (fun g r w x y body inner a =>
    ∀ j, Walk.Scan.Restart p g worker r w x body inner a j →
      evaluate p worker y (Walk.Scan.resumed w x body inner a j) = true)

theorem Returns.scans (program : Duration.SharedEntry.inspect bs = some p)
    (verified : EchoFrameInput.verified bs = true) (localOK : Parser.check p = true)
    (check : Walk.Scan.types p = true) (result : Walk.Scan.resultType p = true)
    (room : 27 ≤ worker.steps) (depth : 2 < worker.depth)
    (paid : ParserRooms p worker) (paths : Returns p worker) : Scans p worker := by
  intro meaning f g decl body x y z q w ran frame sender sp sites inner point loc ops bundle
    accepted pos waiter _ _ yes a received opened typedAt
  obtain ⟨_,code,fn⟩ := Positive.target point
  have good := Walk.layout ran.transferred point.worker bundle (by omega) (by omega)
  obtain ⟨parked,proceed⟩ := Walk.Scan.restart (Duration.SharedEntry.inspected program).1
    verified localOK point fn ran.transferred.carried good check result opened typedAt room depth
  obtain ⟨j,returned⟩ := proceed (paid ran point bundle accepted pos waiter depth room yes
    a received opened typedAt code fn parked)
  have go := paths ran point bundle accepted pos waiter depth room yes
    a received opened typedAt code fn parked j returned
  obtain ⟨n,path⟩ := returned.path
  obtain ⟨k,ok⟩ := evaluated.mp go
  exact evaluated.mpr ⟨k,rewind path ok⟩

#print axioms Returns.scans
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
