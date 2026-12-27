import HostFlowReturn
import HostStackReturn
import HostStackCall

/-! Link the stack of suspended stores to the raw control stack. A call
    installs a fresh frame with its own checked body. A return restores
    the caller's continuation and its previous depth allowance. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {allows : Nat → Bool} {root : Origin} {p : Schema.Program} {f g : Func} {st u : St}
  {m : Calls.State} {c : Raw.Config Window} {b : Raw.Budget} {obs : Machine.Obs}
  {k : Raw.Spine Window} {x next : Window} {site : Nat} {span : Span}

theorem push {dst : Option Nat} {i : Nat} {args : List Arg} {ghosts : List Spec}
    (selected : ClosedCalls p allows) (inv : Active allows root p f b c m)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (top : c.live.stack = .block x :: k)
    (found : machine.fetch x = some (⟨.Call dst (.Fn i) args ghosts,site,span⟩,next))
    (room : c.ticks < b.steps) (quiet : Calls.gentle f (.Call dst (.Fn i) args ghosts) = true)
    (fn : p.fns[i]? = some g) (listed : allows i = true) (plain : g.intrinsic = none)
    (ok : Calls.callee borrow p f st dst i args ghosts = some u)
    (fine : Meets p f u (dest p f allows (.block next::k)).next)
    (w : Effects.World) (rs : Machine.Tape obs) :
    Checked allows c m (Machine.perform p ⟨m,w,rs⟩ (.Call dst (.Fn i) args ghosts)) (Ends allows root p b c) := by
  have good := selected _ listed _ fn
  obtain ⟨_,_,_,code,body,checked⟩ := functionParts good
  have decl := (Bool.and_eq_true_iff.mp good).1
  rcases callStep fn body plain decl live (functionParts inv.good).2.1 inv.standing quiet ok w rs with
    ⟨run,none⟩ | ⟨child,up,run,free,standing,_,destination,frame,same,old,prior,_,tickets,fixed,L,sized,resume⟩
  · rw [run]; exact .inr ⟨rfl,none,x,k,dst,i,args,ghosts,site,span,next,top,listed,found⟩
  rw [run]
  obtain ⟨len,height,unlock,others⟩ := inv.synced
  simp only [Calls.State.depth] at height
  have move : Raw.step machine p b {} c = ⟨.call,.running,⟨Raw.start machine i code false,
      {c.live with stack := .block next::k, waited := false}::c.saved,c.ticks+1⟩⟩ := by
    have low : ¬ c.saved.length + 1 ≥ b.depth := by omega
    rw [Static.fetched' top found room rfl,Calls.planCall rfl fn body]
    simp only [Raw.act,low,if_false]
    rfl
  obtain ⟨post,sub,after⟩ := fine
  have active : Active allows root p g b (Raw.step machine p b {} c).state
      ⟨child,m.input,up::m.saved,m.room-1⟩ := by
    rw [move]
    refine ⟨good,?_,standing,?_,Static.begin g,frame,?_⟩
    · simp only [Calls.Synced,Calls.State.depth,List.length_cons]
      exact ⟨by omega,by omega,rfl,by simpa [unlock] using others⟩
    · obtain ⟨M,long,below⟩ := inv.below
      refine ⟨L,sized,f,post,M,inv.good,prior,after,tickets,long.fixed fixed,?_,?_⟩
      · rw [destination]
        intro outs v returned valid
        obtain ⟨store,restore,model,kept⟩ := resume outs v returned valid
        exact ⟨store,restore,sub _ model,kept⟩
      · rw [same,old]; exact below
    · show Flows p g allows (machine.rest (machine.start code)) (Static.begin g) _
      rw [machine.init]
      exact ⟨_,checked,by simp,by simp⟩
  exact ⟨frame.shape,.inl ⟨by change (Raw.step machine p b {} c).status = _; rw [move],
    rfl,g,active⟩⟩

theorem pop {arg : Option Schema.Operand} {o : Out}
    (inv : Active allows root p f b c m) (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (top : c.live.stack = .block x :: k)
    (found : machine.fetch x = some (⟨.Return arg,site,span⟩,next))
    (room : c.ticks < b.steps) (quiet : Calls.gentle f (.Return arg) = true)
    (ok : action p f allows (.Return arg) st = some o)
    (w : Effects.World) (rs : Machine.Tape obs) :
    Checked allows c m (Machine.perform p ⟨m,w,rs⟩ (.Return arg)) (Ends allows root p b c) := by
  obtain ⟨len,height,unlock,others⟩ := inv.synced
  obtain ⟨L,long,below⟩ := inv.below
  cases saved : m.saved with
  | nil =>
    have alone : c.saved = [] := List.length_eq_zero_iff.mp (by rw [len,saved]; rfl)
    rw [alone,saved] at below
    obtain ⟨start,rfl⟩ := below
    obtain ⟨out,v,run,shape,finish,lengths⟩ := returnStep start long inv.good live inv.standing saved quiet ok w rs
    rw [run]
    refine ⟨shape,.inr ⟨?_,v,rfl,finish,lengths⟩⟩
    rw [Static.fetched' top found room rfl]
    simp [Raw.plan,Raw.act,alone]
  | cons up rest =>
    rw [saved] at below
    cases ctrl : c.saved with
    | nil => rw [ctrl] at below; exact below.elim
    | cons parent ks =>
      rw [ctrl] at below others
      obtain ⟨g,post,M,good,standing,after,tickets,sized,resume,deeper⟩ := below
      obtain ⟨store,run,fixed,frame⟩ := stackReturn (Bool.and_eq_true_iff.mp inv.good).1 live inv.standing
        saved long quiet ok tickets resume standing (functionParts good).2.1 w rs
      have move : Raw.step machine p b {} c = ⟨.ret,.running,⟨parent,ks,c.ticks+1⟩⟩ := by
        rw [Static.fetched' top found room rfl]
        simp only [Raw.plan,Bool.false_eq_true,if_false,Raw.act,ctrl,unlock]
      have active : Active allows root p g b (Raw.step machine p b {} c).state
          ⟨{up with store},m.input,rest,m.room+1⟩ := by
        rw [move]
        refine ⟨good,?_,⟨standing.fn,standing.views,standing.back⟩,
          ⟨M,sized.fixed fixed,deeper⟩,post,frame,after⟩
        simp only [Calls.State.depth,saved,ctrl,List.length_cons] at height len
        exact ⟨by dsimp; omega,by simp only [Calls.State.depth]; omega,others _ (.head _),
          fun a h => others a (.tail _ h)⟩
      rw [run]
      exact ⟨frame.shape,.inl ⟨by change (Raw.step machine p b {} c).status = _; rw [move],
        rfl,g,active⟩⟩

#print axioms push
#print axioms pop
end Makoto.S1.HostLive.StaticFlow
