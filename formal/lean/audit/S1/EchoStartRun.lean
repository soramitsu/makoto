import EchoStartControl

/-! Tie the decoded closure handoff, ordinary worker prefix and loop
    control to the receive. Re-entry uses the same round rule on the
    current store, including any retained range tickets. -/

namespace Makoto.S1.Raw.Full.Goal.EchoStart
open Schema HostLive HostBuffers EchoReceive
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {m : Calls.State}
    {b : Body} {fd task : Int} {s : Store} {bs : Host.Bytes} {u n : Nat} {next : Span}
    {obs : Machine.Obs} {fuel : Budget} {ticks : Nat}

structure Visit (p : Schema.Program) (f : Func) (b : Body) (next : Span) (m : Calls.State)
    (w : Effects.World) {obs : Machine.Obs} (rs : Machine.Tape obs) (s : Store)
    (fd : Int) (bs : Host.Bytes) (u n : Nat) (fuel : Budget)
    (saved : Saved) (first : Bool) (ticks : Nat) : Prop where
  input : Round s fd bs u n
  guardRun : Machine.perform p ⟨Machine.put m s,w,rs⟩ (.Let 7 check) =
    .ok {data := ⟨Machine.put m (guarded s n),w,rs⟩}
  decision : (Machine.engine obs).branch ⟨Machine.put m (guarded s n),w,rs⟩ (.Copy 7) =
    .ok {data := ⟨Machine.put m (guarded s n),w,rs⟩,advice := {condition := decide (n < 1000000)}}
  guardControl : run p fuel (headChoices (decide (n < 1000000)))
    (cursor saved ticks (b.top first)) =
    some (cursor saved (ticks+2) (if n < 1000000 then b.inside 0 else b.outside))
  expired : n = 1000000 → Round (guarded s n) fd bs u n
  body : n < 1000000 →
    run p fuel (bodyChoices (decide (u = 4096))) (cursor saved (ticks+2) (b.inside 0)) =
      some (cursor saved (ticks+6+(if u = 4096 then 1 else 0))
        (if u = 4096 then b.outside else b.inside 4)) ∧
    Round (tested s u n) fd bs u (n+1) ∧ 1000000-(n+1) < 1000000-n
  capacity : n < 1000000 → u = 4096 →
    Trace p (roundOps b.loop.breakSpan u ++ [(9,.Break 0,({} : Advice))])
      ⟨Machine.put m (guarded s n),w,rs⟩ ⟨Machine.put m (tested s u n),w,rs⟩
  request : n < 1000000 → u < 4096 →
    let a := EchoReceive.site fd bs u
    let r := (rs 0 a).val
    0 < a.call.n ∧
    prepare p f (space (tested s u n) u) EchoReceive.kind = some a ∧
    ∃ out, Trace p (roundOps b.loop.breakSpan u ++ path next (decide (r.status ≤ 0)))
      ⟨Machine.put m (guarded s n),w,rs⟩
      ⟨Machine.put m out,Host.charge a.call.op w,Machine.tail rs⟩ ∧
      EchoReceive.Result fd bs u r out

theorem Worker.visit (point : Worker p f b next) (active : m.live.fid = 7)
    (views : m.live.views = []) (ready : Round s fd bs u n) (w : Effects.World)
    (rs : Machine.Tape obs) (saved : Saved) (first : Bool)
    (enough : ticks+2 ≤ fuel.steps)
    (more : n < 1000000 → ticks+6+(if u = 4096 then 1 else 0) ≤ fuel.steps) :
    Visit p f b next m w rs s fd bs u n fuel saved first ticks := by
  have who : Caller p f m := ⟨point.receive.worker,active,views,point.receive.types⟩
  obtain ⟨ran,tested,guarded⟩ := head (w := w) (rs := rs) who ready
  refine ⟨ready,ran,tested,?_,fun _ => guarded,?_,?_,?_⟩
  · simpa only [decide_eq_true_eq] using
      headControl p b saved first (decide (n < 1000000)) enough
  · intro room
    obtain ⟨_,input,less⟩ := enter (w := w) (rs := rs) who point.writable ready room b.loop.breakSpan
    refine ⟨?_,input,less⟩
    simpa only [decide_eq_true_eq] using
      bodyControl p b saved (ticks := ticks+2) (fuel := fuel) (decide (u = 4096))
        (by simpa only [decide_eq_true_eq] using more room)
  · intro room full
    subst u
    exact (filledBreak who point.writable ready room b.loop.breakSpan).1
  · intro room space
    obtain ⟨pos,valid,go⟩ :=
      EchoStart.receive who point.writable ready room space b.loop.breakSpan next w rs
    exact ⟨pos,EchoReceive.checked point.receive.types valid.toInputsOK,go⟩

theorem Worker.begin (point : Worker p f b next) (signed : Data.inRange .I64 fd = true)
    (valid : Data.inRange .U64 task = true) (active : m.live.fid = 7) (views : m.live.views = [])
    (w : Effects.World) (rs : Machine.Tape obs) (saved : Saved)
    (room : ticks+10 ≤ fuel.steps) :
    typed p f (entry fd task) = true ∧
    Trace p (initOps b.loop) ⟨Machine.put m (entry fd task),w,rs⟩
      ⟨Machine.put m (initialized fd task),w,rs⟩ ∧
    run p fuel [{},{},{},{}] ⟨Raw.start machine 7 b.code,saved,ticks⟩ =
      some (cursor saved (ticks+4) (b.top true)) ∧
    Visit p f b next m w rs (initialized fd task) fd (bytes 4096) 0 0 fuel saved true (ticks+4) := by
  have who : Caller p f m := ⟨point.receive.worker,active,views,point.receive.types⟩
  have types := point.receive.types
  simp only [EchoReceive.declared,Bool.and_eq_true] at types
  have sock : localType f 0 (.Int .I64) = true := types.1.1.1.1.1.1.1.2
  obtain ⟨ran,ready⟩ := startup (rs := rs) (w := w) who signed task b.loop
  exact ⟨initialType f point.width sock point.parent signed valid,ran,
    initialControl p b saved (ticks := ticks) (fuel := fuel) (by omega),
    point.visit active views ready w rs saved true (by omega) (fun _ => by simp; omega)⟩

#print axioms Worker.visit
#print axioms Worker.begin
end Makoto.S1.Raw.Full.Goal.EchoStart
