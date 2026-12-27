import HostStaticLocal
import DataCallStep

/-! Assignment in an active frame, including writes through exclusive parameters. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {p : Schema.Program} {f : Func} {st u : Static.St} {m : Calls.State}
  {obs : Machine.Obs} {q : Schema.Place} {o : Schema.Operand}

private theorem written {s : Store} {d : Full.Change}
    (h : TicketTypes f s) (ran : Calls.write f s q o = .ok d) : TicketTypes f d.data := by
  simp only [Calls.write,bindOk,mustOk,pureOk,reqOk] at ran
  obtain ⟨_,_,⟨x,u⟩,read,t,stored,rfl⟩ := ran
  exact (h.read read).assigned stored

private theorem writeInvalid {s : Store} {why : Full.Fault}
    (ran : Calls.write f s q o = .error why) : why = .invalid := by
  simp only [Calls.write,bindError,mustError,reqError,pureError] at ran
  rcases ran with ⟨_,rfl⟩ | ⟨_,_,⟨_,rfl⟩ | ⟨⟨_,_⟩,_,⟨_,rfl⟩ | ⟨_,_,bad⟩⟩⟩ <;> first | rfl | contradiction

/-- An accepted assignment succeeds, leaves suspended callers, world and tape
    alone, and preserves both the static frame and its ticket destinations. -/
theorem assignStep (closed : Static.Closed p f)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m)
    (quiet : Calls.gentle f (.Assign q o) = true)
    (ok : Calls.atomic Calls.values p f st (.Assign q o) = some u)
    (w : Effects.World) (rs : Machine.Tape obs) :
    ∃ out, Machine.perform p ⟨m,w,rs⟩ (.Assign q o) = .ok {data := ⟨Machine.put m out,w,rs⟩} ∧
      StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put m out) := by
  have safe := Calls.inner live.model ok (by intro dst i args ghosts eq; contradiction)
  change Static.Safe (Calls.write f m.live.store q o) (Static.After p f u) at safe
  have protectedViews : ((Calls.touched (.Assign q o)).all fun l => !m.live.views.contains l) = true := by
    rw [live.shared]
    exact (Bool.and_eq_true_iff.mp quiet).1
  cases ran : Calls.write f m.live.store q o with
  | error why =>
    rw [ran] at safe
    have named : Static.Named why := safe
    exact (named.1 (writeInvalid ran)).elim
  | ok d =>
    rw [ran] at safe
    have post : Static.After p f u d := safe
    refine ⟨d.data,?_,live.put closed post.2.2 (written live.tickets ran)⟩
    have dispatched : Machine.perform p ⟨m,w,rs⟩ (.Assign q o) =
        Machine.ordinary ⟨m,w,rs⟩ (do
          let e ← Calls.write f m.live.store q o
          return ⟨Machine.put m e.data,e.advice,e.result⟩) := by
      have plain : Machine.marked p (.Assign q o) = false := rfl
      simp only [Machine.perform,plain,Bool.false_eq_true,ite_false,Calls.perform,live.active,protectedViews]
      rfl
    rw [dispatched,ran]
    change Except.ok (⟨⟨Machine.put m d.data,w,rs⟩,d.advice,d.result⟩ : Machine.Change obs) = _
    rw [post.1,post.2.1]

#print axioms assignStep
end Makoto.S1.HostLive.StaticFlow
