import HostMixedShutdownWorkerLaunch
import HostMixedShutdownWorkerDispatch

/-! Trace an activated worker directly from the initial statement to
    fetch-add, retaining its notification behavior for every old counter. -/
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

def Reads (p : Schema.Program) (worker : Raw.Budget) (m : Mutex.Machine)
    (c : Mutex.Start) (y : Int) : Prop :=
  ∃ w f, m.dispatch c = .next w ∧
    m.dispatch w = .atomic 2 3 (EchoCounter.op .service f) ∧
    ∀ old, Raw.Data.inRange .U64 old = true →
      Retirement p worker (f 35 (EchoCounter.word old)) y

theorem Reads.duty (h : Reads p worker m c y) (law : Duration.ListenerRules p worker m)
    (waiter : y = 0 ∨ y = 1) : Duty p worker m c := by
  obtain ⟨_,_,go,add,stop⟩ := h
  exact .resume go (.add add (fun old valid => finish (stop old valid) law waiter))

theorem activated [Meaning] (h : Duration.SharedEntry.Prefix p f g decl body worker x y z q w)
    (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (bundle : EchoClose.Bundle p g loc body.code ops)
    (accepted : EchoClose.accepts p = true) (tested : statusTypes p = true)
    (pos : 0 < x) (waiter : y = 0 ∨ y = 1)
    (depth : 1 < worker.depth) (room : 27 + (decide (y ≠ 0)).toNat ≤ worker.steps)
    (no : (z.data.host.tape 0 (Duration.SharedEntry.request x)).val.status ≤ 0)
    (law : Duration.ListenerRules p worker m)
    (start : m.dispatch q = .next w) :
    locate p worker w = some (.add 21) ∧ Reads p worker m q y := by
  obtain ⟨t,done,retire⟩ := completing h point.worker bundle accepted tested pos waiter depth room no
  obtain ⟨whereAt,go⟩ := Walk.dispatch h point bundle accepted tested pos waiter depth (by omega)
    (by rw [h.requested];exact no) done.received law
  exact ⟨whereAt,w,_,start,go,retire⟩

#print axioms Reads.duty
#print axioms activated
end Workers
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
