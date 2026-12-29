import EchoHandoffCode

/-! A positive receive produces an inner-loop input and a loan of exactly
    the valid bytes. The first call requires one unit of available depth. -/

namespace Makoto.S1.Raw.Full.Goal.EchoHandoff
open Schema HostLive HostBuffers
open EchoReceive (Free InputsOK put putOther Caller Trace)
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {m : Calls.State} {s t : Store}
  {u n i : Nat} {fd : Int} {bs : Host.Bytes} {r : Host.Reply}
  {obs : Machine.Obs} {w w' : Effects.World} {rs rs' : Machine.Tape obs}
variable {frame sender : Func} {b : EchoStart.Body} {next : Span}
  {sp : EchoFrameCall.Spans} {inner : Inner}

theorem Bridge.caller (point : Bridge p f frame sender b next sp inner)
    (active : m.live.fid = 7) (views : m.live.views = []) : Caller p f m :=
  ⟨point.worker.receive.worker,active,views,point.worker.receive.types⟩

theorem Bridge.receive (point : Bridge p f frame sender b next sp inner)
    (active : m.live.fid = 7) (views : m.live.views = [])
    (input : EchoStart.Round s fd bs u n) (wide : 32 < s.locals.length)
    (w : Effects.World) (rs : Machine.Tape obs)
    (yes : 0 < (rs 0 (EchoReceive.site fd bs u)).val.status) :
    let a := EchoReceive.site fd bs u
    let r := (rs 0 a).val
    ∃ t, Trace p (path next) ⟨Machine.put m s,w,rs⟩
        ⟨Machine.put m t,Host.charge a.call.op w,Machine.tail rs⟩ ∧
      Opened s t fd bs u n r := by
  have who := point.caller active views
  obtain ⟨out,trace,res⟩ := EchoReceive.execute who input.toInputsOK next w rs
  rw [decide_eq_false (Int.not_le.mpr yes)] at trace
  obtain ⟨steps,start⟩ := positive who input wide trace res yes
  exact ⟨_,EchoStart.follow trace steps,start⟩

theorem Bridge.round (point : Bridge p f frame sender b next sp inner)
    (active : m.live.fid = 7) (views : m.live.views = [])
    (input : EchoStart.Round s fd bs u n) (wide : 32 < s.locals.length)
    (room : n < 1000000) (space : u < 4096) (w : Effects.World) (rs : Machine.Tape obs)
    (yes : 0 < (rs 0 (EchoReceive.site fd bs u)).val.status) :
    let a := EchoReceive.site fd bs u
    let r := (rs 0 a).val
    0 < a.call.n ∧
    prepare p f (EchoReceive.space (EchoStart.tested s u n) u) EchoReceive.kind = some a ∧
    ∃ t, Trace p (EchoStart.roundOps b.loop.breakSpan u ++ path next)
      ⟨Machine.put m (EchoStart.guarded s n),w,rs⟩
      ⟨Machine.put m t,Host.charge a.call.op w,Machine.tail rs⟩ ∧
      Opened s t fd bs u (n+1) r := by
  have who := point.caller active views
  obtain ⟨trace,tested,_⟩ := EchoStart.enter (w := w) (rs := rs)
    who point.worker.writable input room b.loop.breakSpan
  have size : (EchoStart.tested s u n).locals.length = s.locals.length := by
    simp [EchoStart.tested,EchoStart.counted,EchoStart.bumped,EchoStart.guarded,put]
  obtain ⟨t,ran,h⟩ := point.receive active views tested (by rw [size]; exact wide) w rs yes
  refine ⟨?_,EchoReceive.checked who.types tested.toInputsOK,t,EchoStart.follow trace ran,
    {h with width := h.width.trans size, args := ?_}⟩
  · change 0 < 4096 - u
    omega
  · intro j small
    exact (h.args j small).trans <| (putOther (by omega : 9 ≠ j)).trans <|
      (putOther (by omega : 6 ≠ j)).trans <| (putOther (by omega : 8 ≠ j)).trans
      (putOther (by omega : 7 ≠ j))

open EchoFrameCall (awaitFrame loan headOp headState checkOp frameOp toFrame)

theorem Opened.lent (h : Opened s t fd bs u n r) :
    Full.view (awaitFrame t (u + r.status.toNat)) loan true =
      some (EchoParse.input (EchoBuffer.view (integers bs) u ++
        (integers r.written).take r.status.toNat)) := by
  rw [h.start.lent.2]
  exact congrArg (fun xs => some (EchoParse.input xs)) h.window.appended

theorem Bridge.launch (point : Bridge p f frame sender b next sp inner)
    (active : m.live.fid = 7) (views : m.live.views = [])
    (h : Opened s t fd bs u n r) (room : 0 < m.room)
    (w : Effects.World) (rs : Machine.Tape obs) :
    let used := u + r.status.toNat
    let head : Machine.Memory obs := ⟨Machine.put m (headState t used),w,rs⟩
    Trace p [(22,inner.kind,({} : Advice)),(23,.Let 19 headOp,({} : Advice))]
      ⟨Machine.put m t,w,rs⟩ head ∧
    (Machine.engine obs).branch head (.Copy 19) =
      .ok {data := head,advice := {condition := true}} ∧
    Trace p [(24,checkOp,({} : Advice)),(25,frameOp,({} : Advice))] head
      ⟨toFrame m (awaitFrame t used) frame
        (EchoBuffer.view (integers bs) u ++ (integers r.written).take r.status.toNat)
        used,w,rs⟩ := by
  have who := point.caller active views
  have beginLoop : Machine.perform p ⟨Machine.put m t,w,rs⟩ inner.kind =
      .ok {data := ⟨Machine.put m t,w,rs⟩} := by
    simp only [Inner.kind,Machine.perform,Machine.marked,Bool.false_eq_true,if_false,Machine.put,
      Calls.perform,who.active,who.fn,must,bind,Except.bind,who.views,Calls.inside]
    simp [Full.perform,require,Machine.ordinary,pure,Except.pure]
  obtain ⟨first,guard,last⟩ := EchoFrameCall.enter who room point.call.access h.start
    (Nat.lt_of_le_of_lt (Nat.zero_le _) h.fresh) w rs
  refine ⟨.step beginLoop first,?_,?_⟩
  · let x := headState t (u + r.status.toNat)
    have read : branch x (.Copy 19) =
        .ok {data := x,advice := {condition := true}} := by
      rw [branch,guard]
      rfl
    dsimp only [x] at read
    simp only [Machine.engine,Calls.branch,Machine.put,Calls.moved,List.all_nil,require,
      ite_true,bind,Except.bind,read]
    rfl
  · rw [← h.window.appended]
    simpa [EchoFrameCall.toFrame,EchoBuffer.view,List.take_take] using last

#print axioms Bridge.round
#print axioms Bridge.launch
end Makoto.S1.Raw.Full.Goal.EchoHandoff
