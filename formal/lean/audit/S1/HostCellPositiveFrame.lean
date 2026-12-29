import HostCellPositiveData

/-! The two saved callers and the shared argument loan are present
    simultaneously. The parser has no further ordinary call depth.
    The worker retains both shared handles in its suspended frame. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Positive
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f frame sender : Func}
  {b : EchoStart.Body} {next : Span} {sp : EchoFrameCall.Spans}
  {inner : EchoHandoff.Inner} {code : Raw.Block} {z child w : Start} {t : Store}

def prepared (q : Start) : Bool :=
  match q.aux 1,q.aux 2,q.ctrl.saved,q.data.host.calls.saved with
  | some (.shared (.mutex 1)),some (.shared (.atomic 2)),[⟨14,_,false,false⟩],[⟨14,_,[],[],none⟩] =>
      (q.aux 0).isNone && (q.aux 3).isNone && clearAfterArgs q.aux &&
      q.data.host.calls.live.fid == 7 && q.data.host.calls.room == 1
  | _,_,_,_ => false

theorem guardOk (d : Child.Dispatch p f b z root.budget cells 1 0 child w) :
    prepared (WorkerTurn.opened w b t) = true := by
  obtain ⟨_,_,_,_,_,_,_,ctrl,_⟩ := d.controls
  unfold prepared WorkerTurn.opened install afterRead HostLive.Machine.put
  simp only [d.held.2,d.suspended,d.caller,d.service,d.space,ctrl]
  rfl

/-- The worker owns the two shared handles in its auxiliary frame.
    Their ordinary arguments stay outside the parser's scalar store. -/
structure Entry (p : Schema.Program) (w : Start) (b : EchoStart.Body)
    (frame : Func) (inner : EchoHandoff.Inner) (code : Raw.Block) (t : Store) (q : Suspended) : Prop where
  exactly : q = parser w b inner frame code t
  slot : p.fns[20]? = some frame
  body : frame.body = some code
  control : q.active.ctrl.live = Raw.start Raw.machine 20 code
  stack : q.active.ctrl.saved = pending b inner :: w.ctrl.saved
  depth : q.active.ctrl.saved.length + 1 = root.budget.depth
  tick : q.active.ctrl.ticks = 27
  running : q.active.data.host.calls.live.fid = 20
  views : q.active.data.host.calls.live.views = [0]
  arguments : (store q.active).locals[0]? = some (EchoParse.input (prefixBytes w)) ∧
    (store q.active).locals[1]? = some (number 4096 .Usize)
  resume : q.active.data.host.calls.live.dst = some 22
  callers : q.active.data.host.calls.saved =
    [{w.data.host.calls.live with store := EchoFrameCall.awaitFrame t (used w)},
     ⟨14,Child.scalars 1 0,[],[],none⟩]
  lent : Raw.Full.view (EchoFrameCall.awaitFrame t (used w)) EchoFrameCall.loan true =
    some (EchoParse.input (prefixBytes w))
  space : q.active.data.host.calls.room = 0
  handles : q.saved = Child.rights cells.mu cells.atom
  emptyParser : q.active.aux = (fun _ => none)
  apart : Separate q.active
  clear : ∀ i, (q.saved i).isSome = true →
    (EchoFrameCall.awaitFrame t (used w)).locals[i]? = some Raw.Full.empty
  world : q.active.data.host.world = Host.charge dataSite.call.op w.data.host.world
  tape : q.active.data.host.tape = HostLive.Machine.tail w.data.host.tape
  stock : q.active.data.stock = w.data.stock ∧ q.active.data.next = w.data.next

theorem layout (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (d : Child.Dispatch p f b z root.budget cells 1 0 child w)
    (body : frame.body = some code) (read : Read w t) :
    Entry p w b frame inner code t (parser w b inner frame code t) := by
  obtain ⟨length,_,_,_,lent⟩ := bytes read
  refine ⟨rfl,point.call.access.frameFn,body,rfl,rfl,?_,rfl,rfl,rfl,?_,rfl,?_,lent,?_,
    d.held.2,rfl,?_,?_,rfl,rfl,rfl,rfl⟩
  · obtain ⟨_,_,_,_,_,_,_,ctrl,_⟩ := d.controls
    change (pending b inner :: w.ctrl.saved).length + 1 = _
    rw [ctrl]
    rfl
  · have hit : (prefixBytes w).take (used w) = prefixBytes w := List.take_of_length_le (by omega)
    simp only [store,parser,park,EchoFrameCall.toFrame,hit]
    exact ⟨rfl,rfl⟩
  · simp only [parser,park,EchoFrameCall.toFrame,EchoFrameCall.descend,d.suspended,d.caller]
  · change w.data.host.calls.room - 1 = 0
    rw [d.space]
    rfl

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

#print axioms guardOk
#print axioms layout
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Positive
