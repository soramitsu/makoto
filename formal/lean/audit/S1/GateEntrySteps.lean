import GateEntryOps

/-! Ordinary steps inside the host driver leave the reply tape and
    random effect history alone. Pop consumes fuel but no tick. -/
namespace Makoto.S1.GateRaw.Entry
open Schema Raw.Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def cursor (k : Stack) (ticks : Nat) : Cursor := ⟨⟨6,k,false,false⟩,[],ticks⟩
def up (mp : Spans) := cursor [.block (suffix mp)] 1
def begin (mp : Spans) := cursor [.block (code mp)] 0

def Done {obs : Obs} (p : Schema.Program) (h : Func) (b : Raw.Budget) (n : Nat)
    (c : Cursor) (s : Calls.State) (w : World) (tape : Machine.Tape obs) : Prop :=
  ∃ out, drive Raw.source (Machine.engine obs) p h b n c ⟨s,w,tape⟩ = .success out ∧
    out.value = number 0 .U8 ∧ out.memory.world = w ∧ out.memory.tape = tape

variable {p : Schema.Program} {f g h : Func} {sp gp mp : Spans} {x : Int}
  {obs : Obs} {w : World} {tape : Machine.Tape obs}

variable {s t : Calls.State} {c z : Cursor} {adv : Raw.Advice} {b : Raw.Budget}
  {k : Stack} {tail : Raw.Block} {n ticks : Nat} {stmt : Stmt}

theorem before (hosts : Drive.bodyless p = true)
    (eff : effectAt Raw.source Calls.engine p h s c.live.stack = .ok {data := t,advice := adv})
    (shape : Calls.shape p t = true)
    (ctrl : (Raw.step Raw.source p b adv c).status = .running ∧
      (Raw.step Raw.source p b adv c).state = z)
    (ok : Done p h b n z t w tape) : Done p h b (n+1) c s w tape := by
  obtain ⟨out,ran,ret,world,rest⟩ := ok
  have free := unspent (.inl ctrl.1)
  have fine : (Machine.engine obs).shape p h ⟨t,w,tape⟩ = true := shape
  have did := Drive.liftOrdinary (w := w) hosts eff tape
  unfold Done
  rw [drive]
  simp only [free,Bool.false_eq_true,ite_false,did,fine,ite_true,ctrl.1,ctrl.2,ran]
  exact ⟨_,rfl,ret,world,rest⟩

theorem nextStep (hosts : Drive.bodyless p = true) (room : ticks < b.steps)
    (eff : Calls.perform p s stmt.kind = .ok {data := t}) (shape : Calls.shape p t = true)
    (plan : Raw.plan p {} stmt = .next)
    (ok : Done p h b n (cursor (.block tail::k) (ticks+1)) t w tape) :
    Done p h b (n+1) (cursor (.block (stmt::tail)::k) ticks) s w tape := by
  refine before (adv := {}) hosts eff shape ?_ ok
  simp only [cursor,Raw.step,Raw.dispatch,Raw.source,Raw.uncons,Raw.fetch,Bool.and_false,
    Bool.false_eq_true,ite_false,show ¬ ticks+1 > b.steps by omega,plan]
  exact ⟨rfl,rfl⟩

theorem pop (hosts : Drive.bodyless p = true) (shape : Calls.shape p s = true)
    (ok : Done p h b n (cursor k ticks) s w tape) :
    Done p h b (n+1) (cursor (.block []::k) ticks) s w tape :=
  before (adv := {}) hosts rfl shape ⟨rfl,rfl⟩ ok

theorem close (m : Main p f h mp) (hosts : Drive.bodyless p = true)
    (shape : Calls.shape p (state (finished x)) = true) (room : ticks < b.steps) :
    Done p h b 1 (cursor [.block [⟨.Return (some (.Copy 3)),8,mp 8⟩]] ticks)
      (state (finished x)) w tape := by
  let c := cursor [.block [⟨.Return (some (.Copy 3)),8,mp 8⟩]] ticks
  let a : Machine.Memory obs := ⟨state (finished x),w,tape⟩
  have eff : effectAt Raw.source Calls.engine p h a.calls c.live.stack =
      .ok {data := a.calls,result := some (number 0 .U8)} := (leave m).1
  have did := Drive.liftOrdinary (w := w) hosts eff tape
  have ctrl : (Raw.step Raw.source p b {} c).status = .returned := by
    simp only [c,cursor,Raw.step,Raw.dispatch,Raw.source,Raw.uncons,Raw.fetch,Bool.and_false,
      Bool.false_eq_true,ite_false,show ¬ ticks+1 > b.steps by omega]
    rfl
  have free := unspent (.inr ctrl)
  have fine : (Machine.engine obs).shape p h a = true := shape
  have ok : (Machine.engine obs).finish p h a (number 0 .U8) = true := (leave m).2
  change ∃ out, drive Raw.source (Machine.engine obs) p h b (0+1) c a = .success out ∧ _
  change effectAt Raw.source (Machine.engine obs) p h a c.live.stack =
    .ok {data := a,result := some (number 0 .U8)} at did
  rw [drive]
  simp only [free,Bool.false_eq_true,ite_false,did,fine,ite_true,ctrl,ok]
  exact ⟨_,rfl,rfl,rfl,rfl⟩

end Makoto.S1.GateRaw.Entry
