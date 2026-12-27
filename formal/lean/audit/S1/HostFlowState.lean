import HostFlowControl

/-! Safety invariant for an isolated activation running with the
    ordinary call stack representation and a tape of host replies. -/
namespace Makoto.S1.HostLive.StaticFlow
open Schema Raw Full Static
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure Inv (p : Schema.Program) (f : Func) (c : Raw.Config Window) (m : Calls.State) : Prop where
  alone : c.saved = []
  bottom : m.saved = []
  standing : Calls.Stands p f m.live
  checked : ∃ st, StaticSite.Frame p f (Calls.viewsOf f) st m ∧ (dest p f c.live.stack).next st

def Ends (p : Schema.Program) (f : Func) (b : Raw.Budget) (c : Raw.Config Window)
    {obs : Machine.Obs} (d : Machine.Change obs) : Prop :=
  Calls.shape p d.data.calls = true ∧
    (((Raw.step machine p b d.advice c).status = .running ∧ d.result = none ∧
      Inv p f (Raw.step machine p b d.advice c).state d.data.calls) ∨
     ((Raw.step machine p b d.advice c).status = .returned ∧
      ∃ v, d.result = some v ∧ Calls.finish p d.data.calls v = true))

variable {p : Schema.Program} {f : Func} {m : Calls.State} {c : Raw.Config Window}
  {u : St} {b : Raw.Budget} {obs : Machine.Obs}

theorem continues (inv : Inv p f c m) {out : Store} {w : Effects.World} {rs : Machine.Tape obs}
    {adv : Raw.Advice} {k : Raw.Spine Window} {n : Nat} {waited : Bool}
    (eq : (Raw.step machine p b adv c).status = .running ∧
      (Raw.step machine p b adv c).state =
        {c with live := {c.live with stack := k, waited := waited}, ticks := n})
    (live : StaticSite.Frame p f (Calls.viewsOf f) u (Machine.put m out))
    (ok : Meets p f u (dest p f k).next) :
    Ends p f b c (obs := obs) {data := ⟨Machine.put m out,w,rs⟩,advice := adv} := by
  obtain ⟨st,sub,next⟩ := ok
  refine ⟨live.shape,.inl ⟨eq.1,rfl,?_⟩⟩
  rw [eq.2]
  exact ⟨inv.alone,inv.bottom,⟨inv.standing.fn,inv.standing.views,inv.standing.back⟩,
    st,⟨live.active,live.shared,live.shape,sub _ live.model,live.tickets⟩,next⟩

#print axioms continues
end Makoto.S1.HostLive.StaticFlow
