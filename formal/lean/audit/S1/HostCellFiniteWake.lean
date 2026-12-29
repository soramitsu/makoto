import HostCellFiniteWakeData

/-! Execute the notifying worker tail. Tasks.Action has no unpark case,
    so return the target alongside the vacated frame. A separate
    Cooperative transition delivers the notification to that target. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Wake
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {g : Func} {z child w : Start}
  {b : EchoStart.Body} {loc : Nat → Span} {sites : EchoCounter.Site → Stmt}
  {t : Store} {x : Int} {sp : Span}

def exit (p : Schema.Program) (q : Start) : Option (Nat × S1.Frame) := do
  guard (EchoClose.accepts p && q.ctrl.ticks == 20 && q.ctrl.live.fid == 7)
  let .block ⟨_,7⟩ :: [] := q.ctrl.live.stack | none
  let f ← p.fns[7]?
  let m ← perform p scalarOps q.data.host
  let v ← signal m
  let n ← EchoStart.run p budget before q.ctrl
  let id ← target p n v
  let vacant ← release f q.aux
  let c ← EchoStart.run p budget after n
  guard (c.ticks == 27 && c.live.fid == 14)
  let e := Raw.step Raw.machine p budget {} c
  let .returned := e.status | none
  guard (e.state.ticks == 28 && finishData p v)
  return (id,vacant)

theorem ready (d : Child.Dispatch p g b z budget cells 1 1 child w)
    (worker : EchoStart.Worker p g b sp) (close : EchoClose.Bundle p g loc b.code sites)
    (accepted : EchoClose.accepts p = true) (h : EchoClose.Live t 1 1)
    (range : Raw.Data.inRange .U64 x = true) :
    exit p (continuation w b t 35 (EchoCounter.word x)) = some (1,fun _ => none) := by
  let q := continuation w b t 35 (EchoCounter.word x)
  have erased := cleared (q := q) close d.held.2
  obtain ⟨_,localOk,next,who⟩ := localTail d worker close h range
  change perform p scalarOps q.data.host = _ at localOk
  obtain ⟨u,v,_,up,_,run,last⟩ := returns d close
  have done : finishData p (memory w t (resultStore w t x)) = true := by
    simp only [finishData,pop d close h x,(finished worker w t x).1,(finished worker w t x).2]
    rfl
  change exit p q = _
  have ran : EchoStart.run p budget before q.ctrl = some (atSignal w b loc) := reaches close w
  have steps : q.ctrl.ticks = 20 := rfl
  have name : q.ctrl.live.fid = 7 := rfl
  have top : q.ctrl.live.stack = [.block ⟨b.code,7⟩] := rfl
  simp only [exit,accepted,steps,name,top,beq_self_eq_true,Bool.and_self,guard,if_true,pure,
    Option.bind_eq_bind,Option.bind_some,close.worker,localOk,next,ran,who,erased,run,up,last,done]

/-- The cooperative parent is selected by the value read at site 56. -/
def deliver (p : Schema.Program) (q : Start) (codes : Cooperative.Codes Raw.Full.Value)
    (parent : Cooperative.Meta Raw.Full.Value) : Option (Cooperative.Meta Raw.Full.Value) := do
  let (id,_) ← exit p q
  guard (id == parent.id)
  return Cooperative.unpark codes parent

theorem posted {q : Start} {frame : S1.Frame} (ok : exit p q = some (1,frame))
    (codes : Cooperative.Codes Raw.Full.Value) (stage : EchoWake.Stage) (count : Nat) :
    deliver p q codes (EchoWake.statusOf codes stage) =
      some (EchoWake.statusOf codes (EchoWake.post stage)) ∧
    EchoWake.localFrame count (EchoWake.post stage) = EchoWake.localFrame count stage := by
  have id : (EchoWake.statusOf codes stage).id = 1 := by cases stage <;> rfl
  obtain ⟨sent,same⟩ := EchoWake.advertised codes stage count
  refine ⟨?_,same⟩
  simp only [deliver,ok,Option.bind_eq_bind,Option.bind_some,id,beq_self_eq_true,
    guard,if_true,pure,sent]

#print axioms ready
#print axioms posted
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Wake
