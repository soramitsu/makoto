import HostMixedShutdownWorkerCloseLocate

/-! The shared-counter cursor carries the same parent, saved caller and
    held handles as the worker that reached the outer loop exit. -/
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


namespace Finish
open EchoStart (cursor)
variable {tick : Nat}


private theorem written {s : Store} {v : Raw.Full.Value} {i : Nat}
    (free : EchoClose.Free s) (clear : v.owners = []) :
    EchoClose.Free (EchoCounter.put s i v) := by
  intro j x found
  by_cases h : i = j
  · subst j
    have lt := (List.getElem?_eq_some_iff.mp found).choose
    simp only [EchoCounter.put,List.length_set] at lt
    simp [EchoCounter.put,lt] at found
    subst x
    exact clear
  exact free j _ (by simpa [EchoCounter.put,h] using found)


theorem ready [Meaning] (call : Transfer p f g decl body b duo x y z q w)
    (worker : EchoStart.Worker p g body sp)
    (sites : EchoClose.Bundle p g loc body.code counter)
    (live : EchoClose.Live t x y)
    (accepted : EchoClose.accepts p = true)
    (room : tick+10+(decide (y ≠ 0)).toNat ≤ b.steps)
    (al : alignedService p g b (before w body tick) (closed w x t) = true) :
    Terminal.Ready p b (counterAt w x body t tick) g body.code loc y := by
  have d := call.carried
  have who : EchoReceive.Caller p g w.data.host.calls :=
    ⟨sites.worker,by rw [d.service],by rw [d.service],worker.receive.types⟩
  have fit := Bool.and_eq_true_iff.mp al
  refine ⟨accepted,⟨sites.worker,who.active,who.views,worker.receive.types⟩,sites.shape,
    sites.suffixAt,rfl,?_,?_,?_,?_,?_,fit.1,fit.2,?_,?_,?_,?_,?_⟩
  · change tick+3 ≠ 0
    omega
  · exact room
  · change (w.aux 1).isSome = true
    rw [d.held.2]
    rfl
  · change w.aux 9 = none
    rw [d.held.2]
    rfl
  · change w.aux 14 = none
    rw [d.held.2]
    rfl
  · change (EchoClose.saved t (second w x).status).locals[3]? = _
    simpa [EchoClose.saved,EchoClose.closed,EchoCounter.put] using live.parentAt
  · change 37 < (EchoClose.saved t (second w x).status).locals.length
    simpa [EchoClose.saved,EchoClose.closed,EchoCounter.put] using live.capacity
  · have no : (number (second w x).status .I64).owners = [] := by
      simp [number,Value.owners,Kind.owns]
    exact written (i := 34) (written (i := 33) live.free no) no
  · change w.data.host.calls.live.back = []
    rw [d.service]
  · change w.data.host.calls.saved ≠ []
    rw [d.suspended]
    simp

#print axioms ready
end Finish
end Walk
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
