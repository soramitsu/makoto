import HostStaticSite
import DataStaticFlow

/-! Lift the one-frame atomic checker to the active frame of the host
    engine. Ordinary local steps preserve the suspended callers, effect
    history and reply tape on success. A named fault remains unchanged. -/
namespace Makoto.S1.HostLive.StaticSite
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Schema.Program} {f : Func} {views : List Nat} {st u : Static.St}
  {m : Calls.State} {k : StmtKind} {out : Store} {obs : Machine.Obs}

theorem Frame.put (live : Frame p f views st m) (closed : Static.Closed p f)
    (model : Static.Models p f u out) (types : TicketTypes f out) :
    Frame p f views u (Machine.put m out) := by
  refine ⟨live.active,live.shared,?_,model,types⟩
  have old := live.shape
  simp only [Calls.shape,Calls.State.acts,Machine.put,List.all_cons,live.active,Bool.and_eq_true]
    at old ⊢
  exact ⟨Static.shaped closed model,old.2⟩

private theorem ordinary (ok : Static.atomic p f st k = some u)
    (quiet : ((Calls.touched k).all fun l => !views.contains l) = true)
    (live : Frame p f views st m) (w : Effects.World) (rs : Machine.Tape obs) :
    Machine.perform p ⟨m,w,rs⟩ k =
      Machine.ordinary ⟨m,w,rs⟩ (do
        let d ← Calls.inside f m.live.store k
        return ⟨Machine.put m d.data,d.advice,d.result⟩) := by
  have plain : Machine.marked p k = false := by
    cases k <;> first | rfl | contradiction
  have protectedViews : ((Calls.touched k).all fun l => !m.live.views.contains l) = true := by
    rw [live.shared]
    exact quiet
  simp only [Machine.perform,plain,Bool.false_eq_true,ite_false,Calls.perform,live.active,
    protectedViews]
  cases k <;> first | rfl | contradiction

/-- An accepted local statement either reports a named language fault or
    makes a frame for the next static state. This includes assignments
    for which Full.perform checks an ordinary mutable local. -/
theorem localStep (closed : Static.Closed p f) (ok : Static.atomic p f st k = some u)
    (quiet : ((Calls.touched k).all fun l => !views.contains l) = true)
    (live : Frame p f views st m) (w : Effects.World) (rs : Machine.Tape obs) :
    Static.Safe (Machine.perform p ⟨m,w,rs⟩ k) (fun d =>
      d.advice = {} ∧ d.result = none ∧
      ∃ out, d.data = ⟨Machine.put m out,w,rs⟩ ∧ Frame p f views u (Machine.put m out)) := by
  rw [ordinary ok quiet live w rs]
  have safe := Static.atomicOk live.model ok
  cases ran : Full.perform f m.live.store k with
  | error why =>
    rw [ran] at safe
    have named : Static.Named why := safe
    rw [Calls.insideError named.1 ran]
    exact named
  | ok d =>
    rw [ran] at safe
    rw [Calls.insideOk ran]
    have post : Static.After p f u d := safe
    exact ⟨post.1,post.2.1,d.data,rfl,live.put closed post.2.2 (live.tickets.atomic ok ran)⟩

#print axioms Frame.put
#print axioms localStep
end Makoto.S1.HostLive.StaticSite
