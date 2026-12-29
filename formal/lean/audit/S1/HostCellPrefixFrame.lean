import HostCellPrefixTime

/-! Start the clock proof with the parser's actual freshly prepared
    store, return continuation, borrowed view and activation time. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
open WorkerTurn (Mem)
open EchoReceive (put numberLive numberFree copy bitLive bitFree)
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8192


variable {p : Schema.Program} {f frame sender : Func} {w v z child : Start} {t : Store}
    {body : EchoStart.Body} {inner : EchoHandoff.Inner} {code : Raw.Block} {q : Positive.Suspended}
    {bs : List UInt8} {chain : Chain} {next : Span} {sp : EchoFrameCall.Spans} {a : Table}


theorem clocked {o : Parser.Result} (ok : inspect p = true)
    (read : Positive.Read w t) (entry : Positive.Entry p w body frame inner code t q)
    (miss : 10 ∉ Positive.prefixBytes w) (ran : Parser.execute p q = some o) :
    Timing o (Positive.used w) := by
  obtain ⟨len,_,positive,_⟩ := Positive.bytes read
  have pos : 0 < (Positive.prefixBytes w).length := by omega
  simp only [inspect,entry.slot,entry.body,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,
    Option.bind_some,Option.isSome_iff_exists,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨⟨width,checked⟩,can⟩,h,base,head,passed⟩ := ok
  have exactCode := Frame.source head
  rw [readback passed] at exactCode
  let m := q.active.data.host
  have empty (i : Nat) (lo : 2 ≤ i) (hi : i ≤ 13) : slot m i = some Raw.Full.empty := by
    unfold m
    rw [entry.exactly]
    change (EchoFrameInput.args _ 4096 ++ List.replicate (frame.locals.length - 2)
      Raw.Full.empty)[i]? = _
    rw [List.getElem?_append_right (by exact lo)]
    change (List.replicate (frame.locals.length - 2) Raw.Full.empty)[i-2]? = _
    simp [show i-2 < frame.locals.length - 2 by omega]
  have who : p.fns[m.calls.live.fid]? = some frame := by unfold m; rw [entry.running,entry.slot]
  have slots : Slots p frame m := ⟨who,entry.views,checked,can,fun i lo hi =>
    ⟨_,empty i lo hi,by simp [Raw.Full.empty,Raw.Full.Value.owners,Raw.Full.Kind.owns]⟩⟩
  have init : Frame.Initial p frame m (Positive.prefixBytes w) :=
    ⟨who,entry.views,pos,entry.arguments.1,entry.arguments.2,fun i lo hi => empty i lo (by omega)⟩
  have start : At p frame o q.active.ctrl.saved 27 [.block ⟨h.frame.code,0⟩] m := by
    have ctrl : q.active.ctrl = state q.active.ctrl.saved 27 [.block ⟨h.frame.code,0⟩] := by
      have first := entry.control
      rw [exactCode] at first
      unfold state
      rw [← entry.tick]
      change q.active.ctrl = ⟨Raw.start Raw.machine 20 h.frame.code,_,_⟩
      rw [← first]
    simp only [Parser.execute,entry.slot,Option.bind_eq_bind,Option.bind_some] at ran
    refine ⟨Raw.rank root.budget q.active.ctrl + 1,?_⟩
    unfold m
    rw [← ctrl]
    exact ran
  have set := start.advance (by decide) (Frame.initial init) rfl (fun _ _ => rfl)
  have begin : At p frame o q.active.ctrl.saved 29 (guardAt h true) (Frame.zeros m) :=
    set.pay (by decide) (Frame.beginLoop init h.frame) (site := 1) (pos := h.base.b) rfl rfl ⟨rfl,rfl⟩
  have index : Index p frame (Frame.zeros m) (Positive.prefixBytes w) 0 :=
    ⟨slots.set (EchoReceive.numberFree ..) 2,(other (by decide : 2 ≠ 0)).trans init.bytes,
      (other (by decide : 2 ≠ 1)).trans init.size,slots.here (by decide) (by decide) _⟩
  rw [← len]
  exact clock index begin pos miss

#print axioms clocked
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Nested.After.Minimum.Prefix
