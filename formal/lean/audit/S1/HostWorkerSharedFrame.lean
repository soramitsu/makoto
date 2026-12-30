import HostWorkerSharedReceive
import HostWorkerSharedFrameControl
import HostCellPositiveData

/-! Enter the original frame function on the issued budget. The
    receive already consumed one tape element. The inner loop and the
    call make no more requests and park the caller's shared handles. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open WorkerTurn (perform install runs matchesAdvice)
open Positive (park called loopAt plan Suspended)

variable {p : Schema.Program} {f g frame sender : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {z q w : Start} {t : Store} {sp : Span}
    {body : EchoStart.Body} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {code : Raw.Block}

abbrev Read (w : Start) (x y : Int) (t : Store) :=
  EchoHandoff.Opened (EchoStart.initialized x y) t x (EchoStart.bytes 4096) 0 1 (reply w x)

def used (w : Start) (x : Int) := (reply w x).status.toNat

def prefixBytes (w : Start) (x : Int) :=
  (HostBuffers.integers (reply w x).written).take (used w x)

def frameState (w : Start) (x : Int) (body : EchoStart.Body) (inner : EchoHandoff.Inner)
    (frame : Func) (code : Raw.Block) (t : Store) : Suspended :=
  park w (called w.ctrl.saved body inner code)
    ⟨EchoFrameCall.toFrame w.data.host.calls (EchoFrameCall.awaitFrame t (used w x))
      frame (prefixBytes w x) (used w x),
      Host.charge (request x).call.op w.data.host.world,HostLive.Machine.tail w.data.host.tape⟩

def ready (b : Raw.Budget) (q : Start) : Bool :=
  match q.aux 1,q.aux 2,q.ctrl.saved,q.data.host.calls.saved with
  | some (.shared (.mutex 1)),some (.shared (.atomic 2)),[⟨14,_,false,false⟩],[⟨14,_,[],[],none⟩] =>
      (q.aux 0).isNone && (q.aux 3).isNone && clearAfterArgs q.aux &&
      q.data.host.calls.live.fid == 7 && q.data.host.calls.room == b.depth - 2
  | _,_,_,_ => false

def advance (p : Schema.Program) (b : Raw.Budget) (q : Start) : Option Suspended := do
  guard (EchoHandoff.verify p && ready b q)
  let kind ← loopAt q.ctrl
  let c ← EchoStart.run p b plan q.ctrl
  let m ← perform p [(22,kind,{}),(23,.Let 19 EchoFrameCall.headOp,{})] q.data.host
  let .ok ⟨u,d,none⟩ := (HostLive.Machine.engine emptyObs).branch m (.Copy 19) | none
  guard (matchesAdvice d {condition := true})
  let v ← perform p [(24,EchoFrameCall.checkOp,{}),(25,EchoFrameCall.frameOp,{})] u
  return park q c v

theorem frameReady (d : Child.Dispatch p g body z b duo x y q w) :
    ready b (opened w body x t) = true := by
  obtain ⟨_,_,_,_,_,_,_,ctrl,_⟩ := d.controls
  unfold ready opened install after HostLive.Machine.put
  simp only [d.held.2,d.suspended,d.caller,d.service,d.space,ctrl,beq_self_eq_true]
  rfl

theorem frameStep (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (d : Child.Dispatch p g body z b duo x y q w)
    (ok : EchoHandoff.verify p = true) (fn : frame.body = some code)
    (read : Read w x y t) (steps : 22 ≤ b.steps) (depth : 1 < b.depth) :
    advance p b (opened w body x t) =
      if 27 ≤ b.steps ∧ 2 < b.depth then some (frameState w x body inner frame code t)
      else none := by
  have one : w.ctrl.saved.length = 1 := by
    obtain ⟨_,_,_,_,_,_,_,ctrl,_⟩ := d.controls
    rw [ctrl]
    rfl
  have loc : loopAt (opened w body x t).ctrl = some inner.kind := Positive.located point
  have run := frameBudget point fn one steps depth
  change EchoStart.run p b plan (opened w body x t).ctrl = _ at run
  simp only [advance,ok,frameReady d,Bool.and_self,guard,if_true,pure,Option.bind_eq_bind,
    Option.bind_some,loc,run]
  split
  · rename_i paid
    have id : w.data.host.calls.live.fid = 7 := by rw [d.service]
    have views : w.data.host.calls.live.views = [] := by rw [d.service]
    have room : 0 < w.data.host.calls.room := by rw [d.space]; omega
    obtain ⟨pre,branch,post⟩ := point.launch id views read room
      (Host.charge (request x).call.op w.data.host.world) (HostLive.Machine.tail w.data.host.tape)
    have init := runs pre
    change perform p _ (opened w body x t).data.host = _ at init
    simp only [Option.bind_some,init,branch,runs post]
    simp only [matchesAdvice,beq_self_eq_true,Bool.and_self,if_true,Option.bind_some,
      Nat.zero_add,EchoBuffer.view,List.take_zero,List.nil_append]
    rfl
  rfl

#print axioms frameReady
#print axioms frameStep
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
