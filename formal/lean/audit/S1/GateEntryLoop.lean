import GateEntryReply

/-! Induct on available driver fuel. Every oracle is admissible at
    every checked site, and none is required to make progress. -/
namespace Makoto.S1.GateRaw.Entry
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {f g h : Func} {sp gp mp : Spans} {x : Int}
  {obs : Obs} {w : World} {tape : Machine.Tape obs}

variable {a : Host.State} {s : Store} {n ticks : Nat}

theorem returned (d : Typed.Decl p f g sp gp) (m : Main p f h mp)
    (hosts : Drive.bodyless p = true) (one : GateLoop.One a)
    (live : LoopStore s (change a (current a tape))) (typed : Typed.Typed p f s)
    (hit : GateLoop.accepts (change a (current a tape)) = true)
    (decision : s.locals[4]? = some (bit true)) :
    inside p h mp n (report a w tape) (control (atGuard sp) ticks)
      ⟨frame s,Host.charge .random w,Machine.tail tape⟩ := by
  obtain ⟨lo,hi,ran⟩ := accepted one hit
  obtain ⟨t,ok,_,path⟩ := Typed.finishPath (obs := obs) (w := Host.charge .random w)
    (n := ticks+2) (rs := []) d live typed
  have exit := (Typed.breakLoop (n := ticks) d typed decision).thenDo path
  apply (segment (tape := Machine.tail tape) m hosts exit rfl).2
  refine ⟨_,deliver d ok.toGood lo hi,(shapes m lo hi).1,?_⟩
  obtain ⟨out,done,ret,world,rest⟩ :=
    continuation (w := Host.charge .random w) (tape := Machine.tail tape)
      (steps := ticks+2+3+7) (ticks := ticks+2+3) m hosts lo hi (Nat.le_refl _)
  apply fromRun (steps := 1+(ticks+2+3+7)) done
  refine ⟨ret,[current a tape],_,_,⟨rfl,trivial⟩,ran,lo,hi,?_,?_⟩
  · rw [world]
    simp [GateLive.charge,Host.charge,Host.shape,Effects.World.step,Effects.Event.kind]
  · rw [rest]; intro i; rfl

theorem loopSafe (d : Typed.Decl p f g sp gp) (m : Main p f h mp)
    (hosts : Drive.bodyless p = true) (live : LoopStore s a) (ty : Typed.Typed p f s)
    (n ticks : Nat) (w : World) (tape : Machine.Tape obs) :
    inside p h mp n (report a w tape) (control (atCall sp) ticks) ⟨frame s,w,tape⟩ := by
  induction n generalizing ticks w tape s a with
  | zero =>
    intro steps fuel small
    have : fuel = 0 := by omega
    subst fuel; rfl
  | succ n ih =>
    obtain ⟨next,typed,status,step⟩ := requestStep (n := n) (Q := report a w tape) (ticks := ticks)
      d m live ty w tape
    obtain ⟨v,k,hv,tv,decision,guardPath⟩ := Typed.guardPath (obs := obs) (n := ticks+1)
      (tail := inLoop sp) (w := Host.charge .random w) (rs := []) d next typed status
    apply step
    apply (segment (tape := Machine.tail tape) m hosts guardPath rfl).2
    cases hit : GateLoop.accepts (change a (current a tape)) with
    | true =>
      rw [hit] at decision
      exact returned (ticks := k) d m hosts live.one hv tv hit decision
    | false =>
      rw [hit] at decision
      have again := Typed.again (obs := obs) (w := Host.charge .random w) (rs := [])
        (n := k) d tv decision
      apply (segment (tape := Machine.tail tape) m hosts again rfl).2
      have more := ih hv tv (k+2) (Host.charge .random w) (Machine.tail tape)
      intro steps fuel room
      exact (more steps fuel room).imp (fun _ _ => retryReport hit)

theorem allTapes (d : Typed.Decl p f g sp gp) (m : Main p f h mp)
    (hosts : Drive.bodyless p = true) (w : World) (tape : Machine.Tape obs) (n : Nat) :
    Check p h n (report GateLoop.initial w tape) (begin mp) ⟨state blank,w,tape⟩ := by
  have first := Typed.start (obs := obs) (w := w) (rs := []) d
  have loop := loopSafe d m hosts started d.first n 3 w tape
  have start := (segment (n := n) (Q := report GateLoop.initial w tape)
    (tape := tape) m hosts first rfl).2 loop
  have eff : effectAt Raw.source Calls.engine p h (state blank) (begin mp).live.stack =
      .ok {data := Calls.Nest.join parent (frame initial)} := enterCall d m
  have shape := Calls.Nest.shaped parent (opening m 0).2.2 (Typed.frameShape d d.initial)
  exact keep (advance (Drive.liftOrdinary hosts eff tape) shape rfl (firstStep d mp 0) start)

end Makoto.S1.GateRaw.Entry
