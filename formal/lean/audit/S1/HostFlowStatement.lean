import HostFlowState
import HostFlowBranch
import HostFlowReturn
import HostFlowAssign

/-! Local control, ordinary instructions and completed host calls share
    the same invariant. Only a bottom-frame return discharges it. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {m : Calls.State} {c : Raw.Config Window}
  {st : St} {b : Raw.Budget} {obs : Machine.Obs} {o : Out}
  {k : Raw.Spine Window} {x next : Window} {stmt' : Stmt}

private theorem enteredBlock (inv : Inv p f c m)
    (top : c.live.stack = .block x :: k) (found : machine.fetch x = some (stmt',next))
    (unlocked : locking stmt' = false) (room : c.ticks < b.steps)
    (fine : Fine p f o (dest p f (.block next::k)))
    {out : Store} {adv : Advice} {body : Block} {u : St} {result : Out}
    {w : Effects.World} {rs : Machine.Tape obs}
    (plan' : Raw.plan p adv stmt' = .enter body)
    (live : StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put m out))
    (checked : block p f body u = some result)
    (joined : ∀ e, result.next = some e → ∃ e', Sub p f e e' ∧ o.next = some e')
    (exits : ∀ e ∈ result.exits, e ∈ o.exits) :
    Ends p f b c (obs := obs) {data := ⟨Machine.put m out,w,rs⟩,advice := adv} := by
  refine continues inv (k := .block (machine.start body):: .block next::k)
    (n := c.ticks+1) (waited := false) ?_ live (.self ?_)
  · have enough : ¬c.ticks + 1 > b.steps := by omega
    simp only [Raw.step,top,Raw.dispatch,found,Raw.fetch,unlocked,Bool.false_and,
      Bool.false_eq_true,if_false,enough,plan']
    exact ⟨rfl,rfl⟩
  · show Flows p f (machine.rest (machine.start body)) u _
    rw [machine.init]
    refine ⟨result,checked,fun e eq => ?_,fun z hz => fine.2 z (exits z hz)⟩
    obtain ⟨_,sub,after⟩ := joined e eq
    exact (fine.1 _ after).after sub

theorem statement (good : function p f = true) (inv : Inv p f c m)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (top : c.live.stack = .block x::k) (found : machine.fetch x = some (stmt',next))
    (room : c.ticks < b.steps) (ok : stmt p f stmt' st = some o)
    (fine : Fine p f o (dest p f (.block next::k)))
    (w : Effects.World) (rs : Machine.Tape obs) :
    Static.Safe (Machine.perform p ⟨m,w,rs⟩ stmt'.kind) (Ends p f b c) := by
  obtain ⟨kind,site,span⟩ := stmt'
  have closed := (functionParts good).2.1
  simp only [stmt,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨_,quiet,ok⟩ := ok
  dsimp only at quiet ⊢
  cases kind
  case Let | Drop | BoundsCheck | RangeCheck | VariantCheck | Ghost | Call | Spawn | WithLock =>
    simp only [action,Option.map_eq_some_iff] at ok
    obtain ⟨u,ok,rfl⟩ := ok
    apply Static.Safe.weaken (StaticSite.instructionSafe closed ok live w rs)
    rintro _ ⟨out,world,tape,rfl,post⟩
    have ctrl := StaticSite.control top found ok live room
    refine continues inv (k := .block next::k) (n := c.ticks+1) (waited := false) ?_ post (fine.1 u rfl)
    rw [ctrl]
    exact ⟨rfl,rfl⟩
  case Assign q arg =>
    simp only [action,Option.map_eq_some_iff] at ok
    obtain ⟨u,ok,rfl⟩ := ok
    obtain ⟨out,run,post⟩ := assignStep closed live quiet ok w rs
    rw [run]
    refine continues inv (k := .block next::k) (n := c.ticks+1) (waited := false) ?_ post (fine.1 u rfl)
    rw [Static.fetched' top found room rfl]
    exact ⟨rfl,rfl⟩
  case If cond yes no =>
    obtain ⟨_,_,_,run,plan',_,_,post,checked,joined,exits⟩ :=
      ifStep closed live quiet ok w rs site span
    rw [run]
    exact enteredBlock inv top found rfl room fine plan' post checked joined exits
  case Switch scrutinee as =>
    obtain ⟨_,_,_,run,plan',_,_,post,checked,joined,exits⟩ :=
      switchStep closed live quiet ok w rs site span
    rw [run]
    exact enteredBlock inv top found rfl room fine plan' post checked joined exits
  case Return arg =>
    obtain ⟨out,v,run,shape,finish⟩ := returnStep good live inv.standing inv.bottom quiet ok w rs
    rw [run]
    refine ⟨shape,.inr ⟨?_,v,rfl,finish⟩⟩
    rw [Static.fetched' top found room rfl]
    simp [Raw.plan,Raw.act,inv.alone]
  case Unreachable =>
    simp only [Machine.perform,Machine.marked,Bool.false_eq_true,if_false,Calls.perform,live.active]
    exact ⟨by decide,by decide,by decide⟩
  case While head cond invs decs body unroll =>
    simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨z,ok,rfl⟩ := ok
    obtain ⟨i,sub,pass,back⟩ := settled (p := p) (f := f) ok
    simp only [Machine.perform,Machine.marked,Bool.false_eq_true,if_false,Calls.perform,live.active]
    refine continues inv (out := m.live.store)
      (k := .loop ⟨site,head,cond,invs,decs,body⟩ .top true::.block next::k)
      (n := c.ticks+1) (waited := false) ?_ live (.self ⟨i,sub,z,pass,back,fun e mem => ?_,fine.2⟩)
    · rw [Static.fetched' top found room rfl]; exact ⟨rfl,rfl⟩
    · obtain ⟨y,eq,sub⟩ := met (p := p) (f := f) mem
      exact (fine.1 y eq).after sub
  case Break depth | Continue depth =>
    simp only [action,Option.some.injEq] at ok
    subst o
    obtain ⟨_,sub,out⟩ := fine.2 _ (.head _)
    obtain ⟨k',eq,go⟩ := unwound (k := .block next::k) out
    simp only [Machine.perform,Machine.marked,Bool.false_eq_true,if_false,Calls.perform,live.active]
    refine continues inv (out := m.live.store) (k := k') (n := c.ticks+1) (waited := false)
      ?_ live (go.after sub)
    rw [Static.fetched' top found room rfl]
    simp only [Raw.plan,Raw.act,eq,moving,Config.set]
    trivial

#print axioms statement
end Makoto.S1.HostLive.StaticFlow
