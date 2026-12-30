import HostMixedShutdownWorkerRoundState

/-! Rebase worker frame facts on a later world and reply tape.
    This does not execute another spawn or change the running task.
    It reuses the data-independent frame layout at the new host state. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open WorkerTurn (Mem Config)
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

namespace Walk
variable {p : Schema.Program} {f g : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {loc : Nat → Span}
    {z q w : Start} {body : EchoStart.Body} {sp : Span}
    {counter : EchoCounter.Site → Stmt} {t : Store}
    {frame sender : Func} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {c d e : Config} {m u v : Mem} {n r : Nat}


namespace Rounds
open EchoStart (cursor)
variable {tick index : Nat} {bs : Host.Bytes}
open EchoReceive (put putOther)
open Finish (Reserved)


open EchoParent

def update (w : Start) (m : Mem) : Start :=
  {w with data := {w.data with host := ⟨w.data.host.calls,m.world,m.tape⟩}}

theorem same {v a : Start}
    (initial : Child.Dispatch p g body z b duo x y q w)
    (later : Child.Dispatch p g body (update z m) b duo x y a v) :
    v = update w m := by
  have ctrl : v.ctrl = w.ctrl := by
    have eq : a.ctrl = q.ctrl := Option.some.inj (later.boot.symm.trans initial.boot)
    have ran := later.ran
    rw [eq,initial.ran] at ran
    exact (congrArg Raw.Event.state ran).symm
  obtain ⟨one,_,_,next,stock⟩ := initial.stable
  obtain ⟨two,world,tape,more,rest⟩ := later.stable
  change Node.mk v.ctrl
    ⟨⟨⟨v.data.host.calls.live,v.data.host.calls.input,v.data.host.calls.saved,
      v.data.host.calls.room⟩,v.data.host.world,v.data.host.tape⟩,v.data.next,v.data.stock⟩ v.aux =
    Node.mk w.ctrl
    ⟨⟨⟨w.data.host.calls.live,w.data.host.calls.input,w.data.host.calls.saved,
      w.data.host.calls.room⟩,m.world,m.tape⟩,w.data.next,w.data.stock⟩ w.aux
  rw [ctrl,later.held.2,initial.held.2,later.service,initial.service,
    later.suspended,initial.suspended,later.caller,initial.caller,later.space,initial.space,
    one,two,world,tape,more,rest,next,stock]
  rfl

theorem refresh [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (point : EchoStart.Worker p g body sp) (step : 0 < b.steps) (depth : 1 < b.depth)
    (m : Mem) :
    ∃ a, Transfer p f g decl body b duo x y (update z m) a (update w m) := by
  have sent := call.issued
  obtain ⟨a,v,made,called,d⟩ := Child.handoff sent point (update z m) b step depth
  have replay := Relay.echoExact point ⟨step,depth⟩ made called d
  have raw : Relay.dispatch p f 4 (Launch.versions f) (Launch.input f)
      (duo.cloned x y) 35 14 captures 7 (Relay.echo duo x y) b (update z m) = some (a,v) := by
    rw [Relay.dispatch,sent.issued]
    exact replay
  obtain ⟨_,_,check,pass⟩ := Relay.fromCheck raw
  rw [sent.issued] at check
  cases Option.some.inj check
  rw [← same call.carried d]
  exact ⟨a,sent,made,called,raw,pass,d⟩

#print axioms same
#print axioms refresh
end Rounds
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
