import HostNullaryEdge

/-! Enter a body with no arguments from any depth. Save both the control
    position and the unmodified caller activation. The entry transition
    consumes a tick but no host response. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable [Meaning] {p : Schema.Program} {f g : Func} {b : Raw.Budget}
  {m : Calls.State} {c : Raw.Config Window} {x next : Window}
  {spine : Raw.Spine Window} {site j dst : Nat} {sp : Schema.Span}
  {obs : Machine.Obs} {w : Effects.World} {I : Continue Window}
  {Q : Machine.Goal Window} {code : Block}

theorem nullaryStep
    (synced : Calls.Synced b c m)
    (fn : p.fns[j]? = some g) (ordinary : g.intrinsic = none)
    (params : g.params = []) (body : g.body = some code)
    (top : c.live.stack = .block x :: spine)
    (found : machine.fetch x = some (⟨.Call (some dst) (.Fn j) [] [],site,sp⟩,next))
    (fresh : spent machine b c = false) (rs : Machine.Tape obs)
    (enter : 0 < m.room →
      I ⟨Raw.start machine j code,
          {c.live with stack := .block next :: spine, waited := false}::c.saved,c.ticks+1⟩
        ⟨⟨j,Goal.loaded g [],[],[],some dst⟩,m.input,m.live::m.saved,m.room-1⟩ w) :
    localGoal p b Q I c
      (effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack) := by
  simp only [top,effectAt,found,Machine.engine,Machine.perform,Machine.marked,fn,
    Option.bind_some,ordinary,Bool.false_eq_true,ite_false]
  cases ran : Calls.perform p m (.Call (some dst) (.Fn j) [] []) with
  | error e => exact Goal.callBad fn (by simp [body]) ran
  | ok d =>
    obtain ⟨room,vs,looks,back,t,given,_,rfl⟩ := Goal.callResult fn (by simp [body]) ran
    rw [params,Calls.lend] at given
    cases given
    have tick := Goal.ticking fresh top found
    obtain ⟨length,depth,_⟩ := synced
    unfold Calls.State.depth at depth
    have enough : ¬ c.saved.length+1 ≥ b.depth := by omega
    simp only [Machine.ordinary,localGoal]
    rw [Static.fetched' top found tick rfl,Calls.planCall rfl fn body]
    simp only [Raw.act,enough,if_false]
    exact enter room

end Makoto.S1.HostLive.StaticFlow.Sequence
