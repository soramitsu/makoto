import HostCellCompleteControl

/-! Connect the positive, complete-line parser result to the real
    sender call. It borrows the full buffer with a separate length,
    and borrows the progress record exclusively until return. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Complete
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Config Mem)
open Positive (used prefixBytes)
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

def buffer (w : Start) :=
  EchoHandoff.received 1 (EchoStart.bytes 4096) 0 (WorkerTurn.first w)

def args (w : Start) := EchoSend.args 1 (buffer w) (Parser.length w)

def send (w v : Start) (sender : Func) (s : Store) : Mem :=
  ⟨EchoFrameCall.toSend v.data.host.calls s sender 1 (buffer w) (Parser.length w),
   v.data.host.world,v.data.host.tape⟩

structure Line (w : Start) : Prop where
  exactLength : Parser.length w = (prefixBytes w).idxOf 10 + 1
  within : Parser.length w ≤ used w
  ready : EchoBuffer.Ready (buffer w) (used w)
  written : EchoBuffer.view (buffer w) (used w) = prefixBytes w

variable {p : Schema.Program} {f frame sender : Func} {b : EchoStart.Body}
    {next : Span} {sp : EchoFrameCall.Spans} {inner : EchoHandoff.Inner}
    {w z child v : Start} {s t : Store} {code : Raw.Block} {q : Positive.Suspended}

theorem line (read : Positive.Read w t) (hit : 10 ∈ prefixBytes w) : Line w := by
  obtain ⟨len,_,_,width,_⟩ := Positive.bytes read
  have pos := List.idxOf_lt_length_iff.mpr hit
  rw [len] at pos
  have same : Parser.length w = (prefixBytes w).idxOf 10 + 1 := by
    rw [Parser.length,EchoFrameInput.expected,len,Nat.min_eq_right width,if_pos pos]
  refine ⟨same,by omega,?_,?_⟩
  · simpa only [buffer,used,Nat.zero_add] using read.start.ready
  · simpa only [buffer,prefixBytes,used,Nat.zero_add,EchoBuffer.view,List.take_zero,List.nil_append]
      using read.window.appended

theorem Line.nonzero (ok : Line w) : Parser.length w ≠ 0 := by rw [ok.exactLength]; omega

theorem Line.finite (ok : Line w) : Parser.length w ≠ EchoBuffer.overflow := by
  have := ok.within
  have := ok.ready.fits
  unfold EchoBuffer.overflow
  omega

theorem Line.readyToSend [Meaning] (complete : Line w) (ok : EchoSend.check p sender = true) :
    Static.Admissible p sender (args w) ∧ Requires p sender (args w) :=
  EchoSend.ready ok (by decide) complete.ready.bytes complete.ready.sized
    (Nat.le_trans complete.within complete.ready.fits)

structure Entry (p : Schema.Program) (w v : Start) (b : EchoStart.Body)
    (inner : EchoHandoff.Inner) (sender : Func) (code : Raw.Block) (t s : Store)
    (q : Positive.Suspended) : Prop where
  line : Line w
  slot : p.fns[5]? = some sender
  body : sender.body = some code
  decision : EchoFrameCall.Decision t s (buffer w) (used w) (Parser.length w)
  exactly : q = Positive.park v (entered v.ctrl b inner code) (send w v sender s)
  tick : q.active.ctrl.ticks = v.ctrl.ticks + 7
  within : q.active.ctrl.ticks ≤ 64
  depth : q.active.ctrl.saved.length + 1 = root.budget.depth
  control : q.active.ctrl.live = Raw.start Raw.machine 5 code
  workers : q.active.ctrl.saved = pending b inner 9 :: w.ctrl.saved
  arguments : (store q.active).locals =
    args w ++ List.replicate (sender.locals.length - 4) Raw.Full.empty
  views : q.active.data.host.calls.live.views = [1]
  loans : q.active.data.host.calls.live.back = [(3,some ⟨26,[]⟩)]
  destination : q.active.data.host.calls.live.dst = some 27
  space : q.active.data.host.calls.room = 0
  callers : q.active.data.host.calls.saved =
    [{w.data.host.calls.live with store := EchoReceive.put s 26 Raw.Full.empty},
     ⟨14,Child.scalars 1 0,[],[],none⟩]
  hole : (EchoReceive.put s 26 Raw.Full.empty).locals[26]? = some Raw.Full.empty
  handles : q.saved = Child.rights cells.mu cells.atom
  parked : q.active.aux = (fun _ => none)
  free : ∀ i, (q.saved i).isSome = true →
    (EchoReceive.put s 26 Raw.Full.empty).locals[i]? = some Raw.Full.empty
  world : q.active.data.host.world = Host.charge WorkerTurn.dataSite.call.op w.data.host.world
  tape : q.active.data.host.tape = HostLive.Machine.tail w.data.host.tape
  stock : q.active.data.stock = w.data.stock ∧ q.active.data.next = w.data.next

theorem reached (point : EchoHandoff.Bridge p f frame sender b next sp inner)
    (d : Child.Dispatch p f b z root.budget cells 1 0 child w)
    (read : Positive.Read w t) (back : Parser.Restored w b inner t v)
    (hit : 10 ∈ prefixBytes w) :
    (∃ c m, run p f 9 v.ctrl v.data.host = some (.cutoff c m) ∧ Limit v.ctrl v.data.host c m) ∨
      ∃ code s c m, run p f 9 v.ctrl v.data.host = some (.done c m) ∧
        Entry p w v b inner sender code t s (Positive.park v c m) := by
  have complete := line read hit
  have live : v.data.host.calls.live.fid = 7 := by
    rw [back.host,Parser.back,Parser.context,d.service]
  have views : v.data.host.calls.live.views = [] := by
    rw [back.host,Parser.back,Parser.context,d.service]
  have room : 0 < v.data.host.calls.room := by rw [back.host]; exact Nat.zero_lt_one
  have who := point.caller live views
  have current : store v = Parser.returned w t := by rw [store,back.host]; rfl
  have clear : EchoFrameCall.Clear (store v) := by
    rw [current]
    have initial : EchoFrameCall.Clear (EchoFrameCall.awaitFrame t (used w)) := by
      simpa only [Nat.zero_add,used] using read.start.lent.1
    exact initial.write _ (EchoReceive.numberFree ..)
  have alive : (store v).locals[18]? = some (bit false) := by
    rw [current,Parser.returned,EchoFrameCall.same 18 (by decide)]
    exact read.start.running
  obtain ⟨s,trace,chosen⟩ := EchoFrameCall.branch who point.call.access.stop clear
    alive back.answer sp v.data.host.world v.data.host.tape
  have keep (i : Nat) (h : i < 18) : s.locals[i]? = t.locals[i]? := by
    rw [chosen.keep i h,current,Parser.returned,EchoFrameCall.same i (by omega)]
  have clean : EchoFrameCall.Clear s := chosen.toSlots
  have call := EchoFrameCall.sendStep (w := v.data.host.world) (rs := v.data.host.tape)
    who room point.call.access.sendFn point.call.access.sendInfo clean
    ((keep 0 (by decide)).trans read.start.socket) ((keep 4 (by decide)).trans read.start.array)
    chosen.length (chosen.progress complete.nonzero complete.finite)
  have info := point.call.access.sendInfo
  simp only [EchoFrameCall.sendOK,Calls.signature,Bool.and_eq_true,Option.isSome_iff_exists] at info
  obtain ⟨code,body⟩ := info.1.1.1.2.1
  obtain ⟨_,_,_,_,_,_,_,ctrl,_⟩ := d.controls
  have below : v.ctrl.saved.length = 1 := by rw [back.closure,ctrl]; rfl
  let mem : Mem := {v.data.host with calls := HostLive.Machine.put v.data.host.calls s}
  change EchoReceive.Trace p _ v.data.host mem at trace
  change HostLive.Machine.perform p mem EchoFrameCall.sendOp =
    .ok ⟨send w v sender s,{},none⟩ at call
  rcases control point body back.worker back.ticks.2 below complete.nonzero complete.finite trace call with
    cutoff|⟨time,done⟩
  · exact .inl cutoff
  refine .inr ⟨code,s,_,_,done,complete,point.call.access.sendFn,body,?_,rfl,rfl,time,?_,rfl,?_,
    rfl,rfl,rfl,rfl,?_,?_,clean.atSlot (by decide) _,back.handles,rfl,?_,?_,?_,back.stock⟩
  · refine ⟨?_,keep,?_⟩
    · rw [current] at chosen
      exact chosen
    · rw [EchoBuffer.first,complete.written]; rfl
  · change (pending b inner 9 :: v.ctrl.saved).length + 1 = _
    rw [List.length_cons,below]
    rfl
  · change pending b inner 9 :: v.ctrl.saved = _
    rw [back.closure]
  · change v.data.host.calls.room - 1 = 0
    rw [back.host]; rfl
  · simp only [Positive.park,send,EchoFrameCall.toSend,EchoFrameCall.descend,back.host,
      Parser.back,Parser.context,d.suspended,d.caller]
  · intro i present
    change (v.aux i).isSome = true at present
    have small : i < 18 := by
      rw [back.handles] at present
      match i with
      | 0 | 1 | 2 => decide
      | _+3 => contradiction
    exact (EchoReceive.putOther (by omega : 26 ≠ i)).trans <|
      (chosen.keep i small).trans (back.apart i present)
  · change v.data.host.world = _
    rw [back.host]; rfl
  · change v.data.host.tape = _
    rw [back.host]; rfl

#print axioms line
#print axioms Line.readyToSend
#print axioms reached

end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Complete
