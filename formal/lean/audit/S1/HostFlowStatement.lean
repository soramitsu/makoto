import HostFlowState
import HostFlowBranch
import HostStackTransfer
import HostStackConsole
import HostFlowAssign
import HostStackFixed

/-! Local control, ordinary instructions and completed host calls share
    the same invariant. Only a bottom-frame return discharges it. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {allows : Nat → Bool} {root : Origin} {p : Schema.Program} {f : Func} {m : Calls.State} {c : Raw.Config Window}
  {st : St} {b : Raw.Budget} {obs : Machine.Obs} {o : Out}
  {k : Raw.Spine Window} {x next : Window} {stmt' : Stmt}

private theorem enteredBlock (inv : Active allows root p f b c m)
    (top : c.live.stack = .block x :: k) (found : machine.fetch x = some (stmt',next))
    (unlocked : locking stmt' = false) (room : c.ticks < b.steps)
    (fine : Fine p f o (dest p f allows (.block next::k)))
    {out : Store} {adv : Advice} {body : Block} {u : St} {result : Out}
    {w : Effects.World} {rs : Machine.Tape obs}
    (plan' : Raw.plan p adv stmt' = .enter body)
    (live : StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put m out))
    (fixed : Calls.Fixed p f m.live.store out)
    (checked : block p f allows body u = some result)
    (joined : ∀ e, result.next = some e → ∃ e', Sub p f e e' ∧ o.next = some e')
    (exits : ∀ e ∈ result.exits, e ∈ o.exits) :
    Ends allows root p b c (obs := obs) {data := ⟨Machine.put m out,w,rs⟩,advice := adv} := by
  refine continues inv (k := .block (machine.start body):: .block next::k)
    (n := c.ticks+1) (waited := false) ?_ live fixed (.self ?_)
  · have enough : ¬c.ticks + 1 > b.steps := by omega
    simp only [Raw.step,top,Raw.dispatch,found,Raw.fetch,unlocked,Bool.false_and,
      Bool.false_eq_true,if_false,enough,plan']
    exact ⟨rfl,rfl⟩
  · show Flows p f allows (machine.rest (machine.start body)) u _
    rw [machine.init]
    refine ⟨result,checked,fun e eq => ?_,fun z hz => fine.2 z (exits z hz)⟩
    obtain ⟨_,sub,after⟩ := joined e eq
    exact (fine.1 _ after).after sub

private theorem instruction {kind : StmtKind} {site : Nat} {span : Span} {u : St}
    (inv : Active allows root p f b c m) (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (top : c.live.stack = .block x::k) (found : machine.fetch x = some (⟨kind,site,span⟩,next))
    (room : c.ticks < b.steps) (ok : StaticSite.instruction p f (Calls.viewsOf f) st kind = some u)
    (fine : Meets p f u (dest p f allows (.block next::k)).next)
    (w : Effects.World) (rs : Machine.Tape obs) :
    Checked allows c m (Machine.perform p ⟨m,w,rs⟩ kind) (Ends allows root p b c) := by
  have safe := StaticSite.instructionSafe (functionParts inv.good).2.1 ok live w rs
  cases run : Machine.perform p ⟨m,w,rs⟩ kind with
  | error why => rw [run] at safe; exact .inl safe
  | ok d =>
    rw [run] at safe
    obtain ⟨out,world,tape,rfl,post⟩ := safe
    have ctrl := StaticSite.control top found ok live room
    refine continues inv (k := .block next::k) (n := c.ticks+1) (waited := false) ?_ post
      (StaticSite.instructionFixed ok live run) fine
    rw [ctrl]
    exact ⟨rfl,rfl⟩

theorem statement (selected : ClosedCalls p allows) (inv : Active allows root p f b c m)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (top : c.live.stack = .block x::k) (found : machine.fetch x = some (stmt',next))
    (room : c.ticks < b.steps) (ok : stmt p f allows stmt' st = some o)
    (fine : Fine p f o (dest p f allows (.block next::k)))
    (w : Effects.World) (rs : Machine.Tape obs) :
    Checked allows c m (Machine.perform p ⟨m,w,rs⟩ stmt'.kind) (Ends allows root p b c) := by
  obtain ⟨kind,site,span⟩ := stmt'
  have closed := (functionParts inv.good).2.1
  simp only [stmt,Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded] at ok
  obtain ⟨_,quiet,ok⟩ := ok
  dsimp only at quiet ⊢
  cases kind
  case Let | Drop | BoundsCheck | RangeCheck | VariantCheck | Ghost | Spawn | WithLock =>
    simp only [action,Option.map_eq_some_iff] at ok
    obtain ⟨u,ok,rfl⟩ := ok
    exact instruction inv live top found room ok (fine.1 u rfl) w rs
  case Call dst callee args ghosts =>
    obtain ⟨i⟩ := callee
    simp only [action] at ok
    split at ok
    · obtain ⟨u,step,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact instruction inv live top found room step (fine.1 u rfl) w rs
    · split at ok
      · rename_i pass
        cases ok
        exact consoleStep inv live top found room quiet pass (fine.1 st rfl) w rs
      · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Static.guarded,Bool.and_eq_true,
          Option.isNone_iff_eq_none,Option.pure_def,Option.some.injEq] at ok
        obtain ⟨_,listed,g,fn,_,⟨_,plain⟩,u,passed,rfl⟩ := ok
        exact push selected inv live top found room quiet fn listed plain passed (fine.1 u rfl) w rs
  case Assign q arg =>
    simp only [action,Option.map_eq_some_iff] at ok
    obtain ⟨u,ok,rfl⟩ := ok
    obtain ⟨out,run,post⟩ := assignStep closed live quiet ok w rs
    rw [run]
    refine continues inv (k := .block next::k) (n := c.ticks+1) (waited := false) ?_ post
      (StaticSite.assignFixed ok live quiet run) (fine.1 u rfl)
    rw [Static.fetched' top found room rfl]
    exact ⟨rfl,rfl⟩
  case If cond yes no =>
    obtain ⟨_,_,_,run,plan',fixed,_,_,post,checked,joined,exits⟩ :=
      ifStep closed live quiet ok w rs site span
    rw [run]
    exact enteredBlock inv top found rfl room fine plan' post fixed checked joined exits
  case Switch scrutinee as =>
    obtain ⟨_,_,_,run,plan',fixed,_,_,post,checked,joined,exits⟩ :=
      switchStep closed live quiet ok w rs site span
    rw [run]
    exact enteredBlock inv top found rfl room fine plan' post fixed checked joined exits
  case Return arg => exact pop inv live top found room quiet ok w rs
  case Unreachable =>
    simp only [Machine.perform,Machine.marked,Bool.false_eq_true,if_false,Calls.perform,live.active]
    exact .inl ⟨by decide,by decide,by decide⟩
  case While head cond invs decs body unroll =>
    simp only [action,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
    obtain ⟨z,ok,rfl⟩ := ok
    obtain ⟨i,sub,pass,back⟩ := settled (p := p) (f := f) ok
    simp only [Machine.perform,Machine.marked,Bool.false_eq_true,if_false,Calls.perform,live.active]
    refine continues inv (out := m.live.store)
      (k := .loop ⟨site,head,cond,invs,decs,body⟩ .top true::.block next::k)
      (n := c.ticks+1) (waited := false) ?_ live (fun _ _ _ _ => .refl)
      (.self ⟨i,sub,z,pass,back,fun e mem => ?_,fine.2⟩)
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
      ?_ live (fun _ _ _ _ => .refl) (go.after sub)
    rw [Static.fetched' top found room rfl]
    simp only [Raw.plan,Raw.act,eq,moving,Config.set]
    trivial

#print axioms statement
end Makoto.S1.HostLive.StaticFlow
