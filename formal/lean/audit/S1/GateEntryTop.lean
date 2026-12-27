import GateEntryRun

/-! Reinsert the complete draw execution into main, including its
    original host state and the unconsumed tail of replies. -/
namespace Makoto.S1.GateRaw.Entry
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

variable {p : Schema.Program} {f g h : Func} {sp gp mp : Spans} {x : Int}
  {obs : Obs} {w : World} {tape : Machine.Tape obs}

theorem run (d : Typed.Decl p f g sp gp) (m : Main p f h mp)
    (hosts : Drive.bodyless p = true) {a : Host.State} {t : Store} (ok : LoopStore t a)
    (lo : 1 ≤ x) (hi : x ≤ 255) {steps n : Nat} {out : Drive.Output Raw.Block obs}
    (ran : drive Raw.source (Machine.engine obs) p f ⟨steps,2⟩ n (entry sp)
      ⟨frame initial,w,tape⟩ = .success out)
    (room : out.state.ticks + 7 ≤ steps) (value : out.value = number x .U8)
    (last : out.memory.calls = frame t) :
    ∃ ans, drive Raw.source (Machine.engine obs) p h ⟨1+steps,3⟩ (out.choices.length + 8 + 1)
      (begin mp) ⟨state blank,w,tape⟩ = .success ans ∧
      ans.value = number 0 .U8 ∧ ans.memory.world = out.memory.world ∧
      ans.memory.tape = out.memory.tape := by
  have valid := (opening m steps).2.2
  have delivery : Machine.Nest.delivery p parent out (state (received x)) := by
    refine ⟨?_,(shapes m lo hi).1⟩
    rw [last,value]
    exact deliver d ok.toGood lo hi
  obtain ⟨ans,done,ret,world,rest⟩ :=
    continuation (w := out.memory.world) (tape := out.memory.tape) m hosts lo hi room
  obtain ⟨ds,replay⟩ := Machine.Nest.replay (u := up mp) valid ran delivery done
  have ctrl := firstStep d mp steps
  have free := unspent (.inl ctrl.1)
  let z : Machine.Memory obs := ⟨Calls.Nest.join parent (frame initial),w,tape⟩
  have did : effectAt Raw.source Calls.engine p h (state blank) (begin mp).live.stack =
      .ok {data := z.calls} := enterCall d m
  have eff := Drive.liftOrdinary (w := w) hosts did tape
  have typed : (Machine.engine obs).shape p h z = true :=
    Calls.Nest.shaped parent valid (Typed.frameShape d d.initial)
  change drive Raw.source (Machine.engine obs) p h _ _ _ z = _ at replay
  change effectAt Raw.source (Machine.engine obs) p h ⟨state blank,w,tape⟩
    (begin mp).live.stack = .ok {data := z} at eff
  change ∃ ans, drive Raw.source (Machine.engine obs) p h
    (Raw.Nesting.budget (up mp) ⟨steps,2⟩) _ _ _ = .success ans ∧ _
  rw [drive]
  simp only [free,Bool.false_eq_true,ite_false,eff,typed,ite_true,ctrl.1,ctrl.2,replay]
  exact ⟨_,rfl,ret,world,rest⟩

theorem window {c : Raw.Config Raw.Window} {steps fuel : Nat}
    {out : Drive.Output Raw.Block obs} (m : Main p f h mp)
    (erase : Raw.erase Raw.machine c = begin mp)
    (did : drive Raw.source (Machine.engine obs) p h ⟨steps,3⟩ fuel
      (begin mp) ⟨state blank,w,tape⟩ = .success out) :
    let b : Raw.Budget := ⟨steps,3⟩
    let s : Machine.Memory obs := ⟨Calls.boot h 6 blank b,w,tape⟩
    ∃ ans, drive Raw.machine (Machine.engine obs) p h b fuel c s = .success ans ∧
      Raw.Full.Correct Raw.machine (Machine.engine obs) p h b c s ans ∧
      ans.value = out.value ∧ ans.memory.world = out.memory.world ∧ ans.memory.tape = out.memory.tape := by
  have distinct : (Calls.engine.books (state blank)).Nodup := by
    simp [Raw.Full.Engine.books,Calls.engine,Calls.State.acts,state,Calls.Act.ids,blank,
      Calls.seen,empty,Raw.Full.Value.owners,Kind.owns]
  dsimp only
  rw [(opening m steps).2.1]
  rw [← erase,← simulates] at did
  cases run' : drive Raw.machine (Machine.engine obs) p h ⟨steps,3⟩ fuel c ⟨state blank,w,tape⟩ with
  | rejected => rw [run'] at did; contradiction
  | success actual =>
    rw [run'] at did
    cases did
    exact ⟨actual,rfl,Machine.correct distinct run',rfl,rfl,rfl⟩

end Makoto.S1.GateRaw.Entry
