import HostMixedShutdownWorkerCloseCheck

/-! A worker retiring after the receive loop needs no further lock.
    The same certificate covers every possible old atomic word. -/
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



variable {a : Store} {tick : Nat}

theorem closeAt [Meaning] (call : Transfer p f g decl body worker duo x y z q w)
    (point : EchoStart.Worker p g body sp)
    (bundle : EchoClose.Bundle p g loc body.code ops)
    (layout : Duration.layout p = true) (accepted : EchoClose.accepts p = true)
    (live : EchoClose.Live a x y) (typedAt : typed p g a = true)
    (hole : a.locals[35]? = some Raw.Full.empty)
    (depth : 1 < worker.depth) (room : tick+10+(decide (y ≠ 0)).toNat ≤ worker.steps) :
    evaluate p worker y (Walk.Finish.start w x body a tick) = true := by
  obtain ⟨path,al,_⟩ := Walk.Finish.cut (tick := tick) call point bundle live typedAt
    depth (by omega)
  have index := Walk.Finish.atAdd bundle (by omega : tick+3 ≤ worker.steps) path
  have free : (Duration.SharedEntry.closed w x a).calls.live.store.locals[35]? = some Raw.Full.empty := by
    change (EchoClose.saved a (Duration.SharedEntry.second w x).status).locals[35]? = _
    simpa [EchoClose.saved,EchoCounter.put,EchoClose.closed] using hole
  have ran := path.steps 0 (Walk.Finish.before w body tick) (Duration.SharedEntry.closed w x a)
    (by unfold alignedService at al; rw [Continuous.run,if_pos al])
  have atAdd : Continuous.counter p worker 2 (Walk.Finish.start w x body a tick) =
      some (Walk.Finish.counterAt w x body a tick) :=
    Walk.Finish.reached call layout bundle accepted (by omega) ran free
  have start := Walk.Finish.ready call point bundle live accepted room al
  have done := Walk.Finish.ending call point bundle live depth start
  have ok := Walk.Finish.certificate start rfl done
  refine evaluated.mpr ⟨0,?_⟩
  rw [accepts,Early.longest,index]
  simp only [Option.bind_eq_bind,Option.bind_some,atAdd,Option.pure_def,Option.any_some,ok]

#print axioms closeAt
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
