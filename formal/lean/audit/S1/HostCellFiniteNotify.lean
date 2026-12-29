import HostCellFiniteWake
import HostCellFiniteService
import HostCellFiniteDetachRun
import HostCellRunComplete

/-! The completion projection accepts only a checked release with
    notification target one. Record the notification separately in the
    cooperative model. The task table tracks completion and the counter. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def work (p : Schema.Program) (q : Start) : Act :=
  if q.ctrl.ticks == 20 then
    match Wake.exit p q with
    | some (1,_) => .ret Raw.Full.unit
    | _ => .fault .invalid
  else service p q

def full (p : Schema.Program) (f : Func) := Detach.machine p f (work p)

variable {p : Schema.Program} {f decl : Func} {b : EchoStart.Body}
    {z child w : Start} {t : Store}

theorem Serving.notify (a : Serving p z child w decl b t) (x : Int)
    (valid : Raw.Data.inRange .U64 x = true) :
    let q := WorkerTurn.continuation w b t 35 (EchoCounter.word x)
    Wake.exit p q = some (1,fun _ => none) ∧
    (full p f).dispatch q = .ret Raw.Full.unit ∧
    ∀ codes stage count,
      Wake.deliver p q codes (EchoWake.statusOf codes stage) =
        some (EchoWake.statusOf codes (EchoWake.post stage)) ∧
      EchoWake.localFrame count (EchoWake.post stage) = EchoWake.localFrame count stage := by
  intro q
  obtain ⟨_,point⟩ := a.point
  obtain ⟨_,_,close⟩ := a.close
  have done : Wake.exit p q = some (1,fun _ => none) :=
    Wake.ready a.handoff point close a.declared a.active valid
  refine ⟨done,?_,Wake.posted done⟩
  have id : q.ctrl.live.fid = 7 := rfl
  have tick : q.ctrl.ticks = 20 := rfl
  have held : q.aux = Child.rights cells.mu cells.atom := a.handoff.held.2
  have miss : advance p budget q (.take 12 8 24 7) = none := by simp [advance,id,guard]
  have no : Mutex.make p budget q = none := by simp [Mutex.make,miss]
  simp [full,Detach.machine,machine,held,Child.rights,Mutex.dispatch,no,Mutex.wrap,
    Detach.act,id,work,tick,done]

theorem Serving.initial (a : Serving p z child w decl b t) :
    Again.Phase (full p f) (some (.live 14 child)) 0 := by
  have hand : (full p f).dispatch child = .next w := Detach.handoff a.handoff a.enter
  refine .initial hand ⟨WorkerTurn.continuation w b t,?_,fun x good => (a.notify x good).2.1⟩
  obtain ⟨_,_,_,_,_,_,_,entry,_⟩ := a.handoff.controls
  have tick : w.ctrl.ticks = 1 := by rw [entry]; rfl
  have forward : (full p f).dispatch w = work p w := Detach.forward a.handoff
  simp [forward,work,tick,a.fired]

#print axioms Serving.notify
#print axioms Serving.initial
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
