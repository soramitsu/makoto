import HostFlowSequence

/-! A helper returns its status by copy. Collect every exclusive
    argument before restoring the destination. The caller sees both
    the status and the updated referents from the same final store. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

variable [Meaning] {p : Schema.Program} {entry g : Func} {b : Raw.Budget}
  {m : Calls.State} {c : Raw.Config Window} {x next : Window}
  {spine : Raw.Spine Window} {site dst source : Nat} {sp : Schema.Span}
  {obs : Machine.Obs} {w : Effects.World} {I : Continue Window}
  {Q : Machine.Goal Window} {v : Full.Value}
  {up : Calls.Act} {rest : List Calls.Act}
  {caller : Raw.Frame Window} {cs : List (Raw.Frame Window)}
  {root : Origin} {slots : List Nat}

private theorem handBack {t r u : Store} {views : List Nat} {back : Calls.Targets}
    {outs : List (Option Schema.Place × Full.Value)}
    (keys : (back.map (·.1)).Nodup) (got : Calls.collect views back t = some (outs,r))
    (put : Calls.resume up (some dst) outs v = some u) :
    Goal.Delivered back up.store t (some dst) v {u with retired := r.retired ++ u.retired} := by
  have delivered := (Goal.collected keys got).1
  simp only [Calls.resume,Option.bind_eq_bind,Option.bind_eq_some_iff] at put
  obtain ⟨s,restore,place⟩ := put
  rw [delivered] at restore
  simp only [Calls.result,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at place
  obtain ⟨_,_,assigned⟩ := place
  exact ⟨up.views,s,restore,u,(Goal.assignSlot assigned).2,rfl⟩

theorem loanReturn (selected : selection p slots = true)
    (inv : Inv slots.contains root p b c m)
    (fn : p.fns[m.live.fid]? = some g)
    (frames : c.saved = caller::cs) (saved : m.saved = up::rest)
    (dest : m.live.dst = some dst) (keys : (m.live.back.map (·.1)).Nodup)
    (top : c.live.stack = .block x :: spine)
    (found : machine.fetch x = some (⟨.Return (some (.Copy source)),site,sp⟩,next))
    (read : Full.readOperand m.live.store (.Copy source) = some (v,m.live.store))
    (fresh : spent machine b c = false) (rs : Machine.Tape obs)
    (resume : ∀ u, Static.Has p false g.ret v →
      Goal.Delivered m.live.back up.store m.live.store (some dst) v u →
      Calls.shape p ⟨{up with store := u},m.input,rest,m.room+1⟩ = true →
      I ⟨caller,cs,c.ticks+1⟩ ⟨{up with store := u},m.input,rest,m.room+1⟩ w) :
    localGoal p b Q I c
      (effectAt machine (Machine.engine obs) p entry ⟨m,w,rs⟩ c.live.stack) := by
  have progress := advance (f := entry) (closedCalls selected) inv fresh w rs
  have actual : Calls.perform p m (.Return (some (.Copy source))) =
      Calls.answer p m m.live.store v := by
    simp [Calls.perform,fn,Calls.touched,Calls.moved,read,Full.must,Full.require,
      Bind.bind,Except.bind]
  simp only [top,effectAt,found,Machine.engine,Machine.perform,Machine.marked,
    Bool.false_eq_true,ite_false,actual] at progress ⊢
  cases step : Calls.answer p m m.live.store v with
  | error why =>
    have bad := Goal.answerBad step
    exact fun named => named.1 bad
  | ok d =>
    rw [step] at progress
    simp only [Calls.answer,saved,bindOk,mustOk,reqOk,pureOk,
      Prod.exists,Bool.and_eq_true] at step
    obtain ⟨f,index,outs,r,got,_,⟨_,fit⟩,u,put,rfl⟩ := step
    rw [fn] at index
    cases index
    rw [dest] at put
    have returned : (Raw.step machine p b {} c).state = ⟨caller,cs,c.ticks+1⟩ := by
      rw [Static.fetched' top found (Goal.ticking fresh top found) rfl]
      simp only [Raw.plan,Bool.false_eq_true,if_false,Raw.act,frames]
    simp only [Machine.ordinary,localGoal,returned]
    exact resume _ (Static.fitsHas fit) (handBack keys got put) progress.1

#print axioms loanReturn
end Makoto.S1.HostLive.StaticFlow.Sequence
