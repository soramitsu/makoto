import HostCellPositiveControl

/-! Execute the recovered while statement, branch and call against the
    same memory as the control cursor. The parser borrows exactly the
    prefix written by the first receive. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Positive
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

/-- The parser uses local 1 for its scalar limit. Leave the worker's
    shared wrapper at local 1 in the suspended caller, never in the
    active parser's auxiliary frame. -/
structure Suspended where
  active : Start
  saved : S1.Frame

def park (q : Start) (c : WorkerTurn.Config) (m : WorkerTurn.Mem) : Suspended :=
  ⟨⟨c,{q.data with host := m},fun _ => none⟩,q.aux⟩

def advanceFrame (p : Schema.Program) (q : Start) : Option Suspended := do
  guard (EchoHandoff.verify p)
  let kind ← loopAt q.ctrl
  let m ← perform p [(22,kind,{}),(23,.Let 19 EchoFrameCall.headOp,{})] q.data.host
  let .ok ⟨u,d,none⟩ := (HostLive.Machine.engine emptyObs).branch m (.Copy 19) | none
  guard (matchesAdvice d {condition := true})
  let v ← perform p [(24,EchoFrameCall.checkOp,{}),(25,EchoFrameCall.frameOp,{})] u
  let c ← EchoStart.run p root.budget plan q.ctrl
  return park q c v

def used (w : Start) := (first w).status.toNat

def prefixBytes (w : Start) : List Int :=
  (HostBuffers.integers (first w).written).take (used w)

def parser (w : Start) (b : EchoStart.Body) (inner : EchoHandoff.Inner)
    (frame : Func) (code : Raw.Block) (t : Store) : Suspended :=
  park w (called w.ctrl.saved b inner code)
    ⟨EchoFrameCall.toFrame w.data.host.calls (EchoFrameCall.awaitFrame t (used w))
      frame (prefixBytes w) (used w),
      Host.charge dataSite.call.op w.data.host.world,HostLive.Machine.tail w.data.host.tape⟩

variable {p : Schema.Program} {f frame sender : Func}
  {b : EchoStart.Body} {next : Span} {sp : EchoFrameCall.Spans}
  {inner : EchoHandoff.Inner} {code : Raw.Block} {z child w : Start} {t : Store}

abbrev Read (w : Start) (t : Store) :=
  EchoHandoff.Opened WorkerTurn.initial t 1 (EchoStart.bytes 4096) 0 1 (first w)

theorem enters (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (d : Child.Dispatch p f b z root.budget cells 1 0 child w)
    (ok : EchoHandoff.verify p = true) (body : frame.body = some code) (read : Read w t) :
    advanceFrame p (WorkerTurn.opened w b t) = some (parser w b inner frame code t) := by
  have id : w.data.host.calls.live.fid = 7 := by rw [d.service]
  have views : w.data.host.calls.live.views = [] := by rw [d.service]
  have room : 0 < w.data.host.calls.room := by rw [d.space]; decide
  have one : w.ctrl.saved.length = 1 := by
    obtain ⟨_,_,_,_,_,_,_,ctrl,_⟩ := d.controls
    rw [ctrl]; rfl
  obtain ⟨pre,branch,post⟩ := point.launch id views read room
    (Host.charge dataSite.call.op w.data.host.world) (HostLive.Machine.tail w.data.host.tape)
  have loc : loopAt (WorkerTurn.opened w b t).ctrl = some inner.kind := located point
  have run := control point body one
  change EchoStart.run p root.budget plan (WorkerTurn.opened w b t).ctrl = _ at run
  have init := runs pre
  change perform p _ (WorkerTurn.opened w b t).data.host = _ at init
  simp only [advanceFrame,ok,guard,if_true,pure,Option.bind_eq_bind,Option.bind_some,
    loc,init,branch,runs post,run]
  simp only [matchesAdvice,beq_self_eq_true,Bool.and_self,if_true,Option.bind_some,
    Nat.zero_add,EchoBuffer.view,List.take_zero,List.nil_append]
  rfl

theorem bytes (read : Read w t) :
    (prefixBytes w).length = used w ∧ EchoParse.Bytes (prefixBytes w) ∧
    0 < used w ∧ used w ≤ 4096 ∧
    Raw.Full.view (EchoFrameCall.awaitFrame t (used w)) EchoFrameCall.loan true =
      some (EchoParse.input (prefixBytes w)) := by
  have hit := read.window.appended
  have len := read.window.ready.length
  have typed := read.window.ready.prefix
  have width := read.window.ready.fits
  have loaned := read.lent
  rw [hit] at len typed
  simp only [Nat.zero_add,EchoBuffer.view,List.take_zero,List.nil_append] at len typed width loaned
  have positive := read.positive
  exact ⟨len,typed,by unfold used; omega,width,loaned⟩

theorem checkedInput [Meaning] (read : Read w t) (frameOk : EchoFrameInput.check p frame = true) :
    Static.Admissible p frame (EchoFrameInput.args (prefixBytes w) 4096) ∧
      Requires p frame (EchoFrameInput.args (prefixBytes w) 4096) := by
  obtain ⟨len,typed,_,width,_⟩ := bytes read
  exact EchoFrameInput.ready frameOk typed (by omega) (by decide)

#print axioms enters
#print axioms bytes
#print axioms checkedInput
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Positive
