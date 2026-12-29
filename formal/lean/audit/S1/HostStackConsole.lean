import HostFlowState
import HostConsoleRule
import DataCallFlow

/-! A projected console call observes a literal, a live scalar or a checked
    byte slice.
    The data machine does not record console output history. No
    activation or host reply is consumed by this operation. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {allows : Nat → Bool} {root : Origin} {p : Schema.Program} {f g : Func} {st : St}
  {m : Calls.State} {c : Raw.Config Window} {b : Raw.Budget} {obs : Machine.Obs}
  {k : Raw.Spine Window} {x next : Window} {site : Nat} {span : Span}
  {dst : Option Nat} {i : Nat} {args : List Arg} {ghosts : List Spec}

private theorem unmarked {out : Calls.Output} (fn : p.fns[i]? = some g)
    (ok : Calls.output g dst args ghosts = some out) :
    Machine.marked p (.Call dst (.Fn i) args ghosts) = false := by
  simp only [Machine.marked,fn,Option.bind_some]
  split <;> try rfl
  rename_i op host
  unfold Calls.output at ok
  split at ok <;> try contradiction
  simp [host] at ok

private theorem readyEvent {out : Calls.Output}
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (ok : readyConsoleOutput p f st out = true) :
    ∃ event, out.event m.live.store = some event ∧ Calls.emit m out = .ok {data := m} := by
  cases out with
  | literal | scalar => exact Calls.readyEvent live.model ok
  | bytes q =>
    obtain ⟨_,_,_,_,_,read⟩ := consoleBytes live.model live.typed ok
    exact ⟨_,read,by simp [Calls.emit,read]⟩

theorem consoleEvent (standing : Calls.Stands p f m.live)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (quiet : Calls.gentle f (.Call dst (.Fn i) args ghosts) = true)
    (ok : console p f st dst i args ghosts = true)
    (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ g out event, p.fns[i]? = some g ∧ g.body = none ∧
      Calls.output g dst args ghosts = some out ∧ out.event m.live.store = some event ∧
      Machine.perform p ⟨m,w,rs⟩ (.Call dst (.Fn i) args ghosts) =
        .ok {data := ⟨m,w,rs⟩} := by
  obtain ⟨out,callee,ready⟩ := consoleReady ok
  obtain ⟨g,fn,printed⟩ := Option.bind_eq_some_iff.mp callee
  obtain ⟨body,native⟩ := Calls.outputBody printed
  obtain ⟨event,read,sent⟩ := readyEvent live ready
  refine ⟨g,out,event,fn,body,printed,read,?_⟩
  simp only [Machine.perform,unmarked fn printed,Bool.false_eq_true,ite_false,
    Calls.performCall standing quiet,Calls.reach,fn,must,Bind.bind,Except.bind,native,printed,sent]
  rfl

theorem consoleStep (inv : Active allows root p f b c m)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (top : c.live.stack = .block x :: k)
    (found : machine.fetch x = some (⟨.Call dst (.Fn i) args ghosts,site,span⟩,next))
    (room : c.ticks < b.steps) (quiet : Calls.gentle f (.Call dst (.Fn i) args ghosts) = true)
    (ok : console p f st dst i args ghosts = true)
    (fine : Meets p f st (dest p f allows (.block next::k)).next)
    (w : Effects.World) (rs : Machine.Tape obs) :
    Checked allows c m (Machine.perform p ⟨m,w,rs⟩ (.Call dst (.Fn i) args ghosts)) (Ends allows root p b c) := by
  obtain ⟨g,_,_,fn,body,_,_,run⟩ := consoleEvent inv.standing live quiet ok w rs
  rw [run]
  refine continues (out := m.live.store) (adv := {}) (w := w) (rs := rs)
    (k := .block next::k) (n := c.ticks+1) (waited := false) inv ?_ live (fun _ _ _ _ => .refl) fine
  rw [Static.fetched' top found room rfl]
  simp only [Raw.plan,Raw.invoke,fn,body]
  exact ⟨rfl,rfl⟩

#print axioms consoleEvent
#print axioms consoleStep
end Makoto.S1.HostLive.StaticFlow
