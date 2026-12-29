import HostMutableJoin

/-! Enter an ordinary body at any depth, keeping the store after the
    argument reads in the suspended caller. The checked step supplies
    the layout of the actual child store, even for exclusive loans. -/
namespace Makoto.S1.HostLive.StaticFlow.Sequence
open Schema Raw Full Goal Machine.VC
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable [Meaning] {p : Schema.Program} {f g : Func} {b : Raw.Budget}
  {m : Calls.State} {c : Raw.Config Window} {x next : Window}
  {spine : Raw.Spine Window} {site j dst : Nat} {sp : Schema.Span}
  {obs : Machine.Obs} {w : Effects.World} {I : Continue Window}
  {Q : Machine.Goal Window} {code : Block} {slots : List Nat}
  {root : Origin} {xs : List Arg}

theorem mutableEnter (selected : selection p slots = true) (inv : Inv slots.contains root p b c m)
    (fn : p.fns[j]? = some g) (ordinary : g.intrinsic = none) (body : g.body = some code)
    (top : c.live.stack = .block x :: spine)
    (found : machine.fetch x = some (⟨.Call (some dst) (.Fn j) xs [],site,sp⟩,next))
    (fresh : spent machine b c = false) (rs : Machine.Tape obs)
    (enter : ∀ vs looks back t, 0 < m.room →
      Calls.lend p (Calls.elems p g) m.live.store 0 g.params xs = some (vs,looks,back,t) →
      Full.typed p g (Goal.loaded g vs) = true →
      I ⟨Raw.start machine j code,
          {c.live with stack := .block next :: spine, waited := false}::c.saved,c.ticks+1⟩
        ⟨⟨j,Goal.loaded g vs,looks.map (·.1),back,some dst⟩,
          m.input,{m.live with store := t}::m.saved,m.room-1⟩ w) :
    localGoal p b Q I c
      (effectAt machine (Machine.engine obs) p f ⟨m,w,rs⟩ c.live.stack) := by
  have progress := advance (f := f) (closedCalls selected) inv fresh w rs
  simp only [top,effectAt,found,Machine.engine,Machine.perform,Machine.marked,fn,
    Option.bind_some,ordinary,Bool.false_eq_true,ite_false] at progress ⊢
  cases ran : Calls.perform p m (.Call (some dst) (.Fn j) xs []) with
  | error e => exact Goal.callBad fn (by simp [body]) ran
  | ok d =>
    rw [ran] at progress
    obtain ⟨room,vs,looks,back,t,given,_,rfl⟩ := Goal.callResult fn (by simp [body]) ran
    have shape : Calls.shape p ⟨⟨j,Goal.loaded g vs,looks.map (·.1),back,some dst⟩,
        m.input,{m.live with store := t}::m.saved,m.room-1⟩ = true := progress.1
    have typed := Goal.actTyped shape fn
    have tick := Goal.ticking fresh top found
    obtain ⟨_,current⟩ := inv
    obtain ⟨length,depth,_⟩ := current.synced
    unfold Calls.State.depth at depth
    have enough : ¬ c.saved.length+1 ≥ b.depth := by omega
    simp only [Machine.ordinary,localGoal]
    rw [Static.fetched' top found tick rfl,Calls.planCall rfl fn body]
    simp only [Raw.act,enough,if_false]
    exact enter vs looks back t room given typed

#print axioms mutableEnter
end Makoto.S1.HostLive.StaticFlow.Sequence
