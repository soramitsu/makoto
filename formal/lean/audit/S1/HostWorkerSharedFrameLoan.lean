import HostWorkerSharedFrame

/-! The parser receives only the bytes admitted by the original
    reply. The waiting thread and both handles stay in its callers.
    Varying the depth changes only the remaining call allowance. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
open Schema Raw.Full Raw.Full.Goal EchoParent
open HostReserve.VC.Package.Echo.Parent (emptyObs)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Positive (Suspended park pending)

variable {p : Schema.Program} {f g frame sender : Func} {decl : Out}
    {x y : Int} {b : Raw.Budget} {z q w : Start} {t : Store} {sp : Span}
    {body : EchoStart.Body} {sites : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {code : Raw.Block}

theorem Read.bytes (read : Read w x y t) :
    (prefixBytes w x).length = used w x ∧ EchoParse.Bytes (prefixBytes w x) ∧
    0 < used w x ∧ used w x ≤ 4096 ∧
    Raw.Full.view (EchoFrameCall.awaitFrame t (used w x)) EchoFrameCall.loan true =
      some (EchoParse.input (prefixBytes w x)) := by
  have hit := read.window.appended
  have len := read.window.ready.length
  have typed := read.window.ready.prefix
  have width := read.window.ready.fits
  have loaned := read.lent
  rw [hit] at len typed
  simp only [Nat.zero_add,EchoBuffer.view,List.take_zero,List.nil_append] at len typed width loaned
  have positive := read.positive
  exact ⟨len,typed,by unfold used; omega,width,loaned⟩

theorem Read.arguments [Meaning] (read : Read w x y t)
    (ok : EchoFrameInput.check p frame = true) :
    Static.Admissible p frame (EchoFrameInput.args (prefixBytes w x) 4096) ∧
      Requires p frame (EchoFrameInput.args (prefixBytes w x) 4096) := by
  obtain ⟨len,typed,_,width,_⟩ := read.bytes
  exact EchoFrameInput.ready ok typed (by omega) (by decide)

structure ParserEntry (p : Schema.Program) (b : Raw.Budget) (w : Start) (x y : Int)
    (body : EchoStart.Body) (frame : Func) (inner : EchoHandoff.Inner) (code : Raw.Block)
    (t : Store) (r : Suspended) : Prop where
  exactly : r = frameState w x body inner frame code t
  slot : p.fns[20]? = some frame
  bodyAt : frame.body = some code
  control : r.active.ctrl.live = Raw.start Raw.machine 20 code
  stack : r.active.ctrl.saved = pending body inner :: w.ctrl.saved
  charged : r.active.ctrl.ticks = 27 ∧ r.active.ctrl.saved.length = 2
  running : r.active.data.host.calls.live.fid = 20
  views : r.active.data.host.calls.live.views = [0]
  arguments : (store r.active).locals[0]? = some (EchoParse.input (prefixBytes w x)) ∧
    (store r.active).locals[1]? = some (number 4096 .Usize)
  resume : r.active.data.host.calls.live.dst = some 22
  callers : r.active.data.host.calls.saved =
    [{w.data.host.calls.live with store := EchoFrameCall.awaitFrame t (used w x)},
     ⟨14,Child.scalars x y,[],[],none⟩]
  lent : Raw.Full.view (EchoFrameCall.awaitFrame t (used w x)) EchoFrameCall.loan true =
    some (EchoParse.input (prefixBytes w x))
  depth : r.active.data.host.calls.room + 3 = b.depth
  handles : r.saved = Child.rights duo.mu duo.atom
  emptyParser : r.active.aux = (fun _ => none)
  apart : Separate r.active
  clear : ∀ i, (r.saved i).isSome = true →
    (EchoFrameCall.awaitFrame t (used w x)).locals[i]? = some Raw.Full.empty
  world : r.active.data.host.world = Host.charge (request x).call.op w.data.host.world
  tape : r.active.data.host.tape = HostLive.Machine.tail w.data.host.tape
  stock : r.active.data.stock = w.data.stock ∧ r.active.data.next = w.data.next

theorem layout (point : EchoHandoff.Bridge p g frame sender body sp sites inner)
    (d : Child.Dispatch p g body z b duo x y q w)
    (fn : frame.body = some code) (read : Read w x y t) (depth : 2 < b.depth) :
    ParserEntry p b w x y body frame inner code t (frameState w x body inner frame code t) := by
  obtain ⟨length,_,_,_,lent⟩ := read.bytes
  refine ⟨rfl,point.call.access.frameFn,fn,rfl,rfl,⟨rfl,?_⟩,rfl,rfl,?_,rfl,?_,lent,?_,
    d.held.2,rfl,?_,?_,rfl,rfl,rfl,rfl⟩
  · obtain ⟨_,_,_,_,_,_,_,ctrl,_⟩ := d.controls
    change (pending body inner :: w.ctrl.saved).length = 2
    rw [ctrl]
    rfl
  · have hit : (prefixBytes w x).take (used w x) = prefixBytes w x :=
      List.take_of_length_le (by omega)
    simp only [store,frameState,park,EchoFrameCall.toFrame,hit]
    exact ⟨rfl,rfl⟩
  · simp only [frameState,park,EchoFrameCall.toFrame,EchoFrameCall.descend,d.suspended,d.caller]
  · change w.data.host.calls.room - 1 + 3 = b.depth
    rw [d.space]
    omega
  · intro i hit
    change (none : Option S1.Value).isSome = true at hit
    contradiction
  · intro i hit
    change (w.aux i).isSome = true at hit
    rw [d.held.2] at hit
    match i with
    | 0 | _+3 => contradiction
    | 1 =>
      exact (EchoFrameCall.measureSame (by decide) (by decide)).trans <|
        (EchoReceive.putOther (by decide : 19 ≠ 1)).trans (read.args 1 (by decide))
    | 2 =>
      exact (EchoFrameCall.measureSame (by decide) (by decide)).trans <|
        (EchoReceive.putOther (by decide : 19 ≠ 2)).trans (read.args 2 (by decide))

#print axioms Read.bytes
#print axioms Read.arguments
#print axioms layout
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Duration.SharedEntry
