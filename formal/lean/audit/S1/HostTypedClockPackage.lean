import HostTypedClockPrefixWindows

/-! State the safety obligation by matching on the actual production
    of the decoded dispatcher. This excludes every unaccounted fault.
    A handoff outside the residual table contradicts the direct proof
    for that body on this very request. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Package
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {ids : List Nat}
    {obs : Machine.Obs} {f : Func} {code : Raw.Block} {a : HostBox.Request obs}
    {d : Driver obs} {drivers : Coverage.Drivers} {fid : Nat}


def Safe [Meaning] (bs : List UInt8) (p : Schema.Program) (ids : List Nat)
    (a : HostBox.Request obs) (f : Func) (d : Driver obs) : Prop :=
  match Dispatch.read bs a with
  | .ordinary (.success out) =>
    HostReserve.enter p a = .success out ∧ HostReserve.entry bs a = .success out ∧
    Dispatch.Rules.Restored p f a out ∧
    Promises p f a.args out.memory.host.calls.live.store out.value ∧ Predicted p a out
  | .ordinary (.rejected why site ticks) =>
    why = .limit ∧ Prefix.AtLimit p a site ticks ∧ Limited bs p a
  | .handoff q =>
    a.fid ∈ ids ∧ Entry.enter p a = some q ∧
    HostReserve.enter p a = .rejected .invalid
      (Raw.Full.place Raw.machine q.ctrl.live.stack) (q.ctrl.ticks+1) ∧
    Service.Correct p a f d (.handoff q)

theorem safe [Meaning] (outside : Mixed.Outside (@Carried) bs p ids)
    (eqs : Goal.Follows p (inferInstance : Meaning)) (idx : p.fns[a.fid]? = some f)
    (body : f.body = some code) (good : Static.Admissible p f a.args)
    (pre : Requires p f a.args) (ok : Mixed.Decision (@Carried) bs p a f d true) :
    Safe bs p ids a f d := by
  unfold Safe
  rcases ok with ⟨out,dispatch,run,entry,played,restored,post⟩ |
    ⟨q,dispatch,start,stopped,correct,_⟩ | ⟨_,no⟩
  · rw [dispatch]
    exact ⟨run,entry,restored,post,predicted run played⟩
  · rw [dispatch]
    refine ⟨?_,start,stopped,correct⟩
    apply Classical.byContradiction
    intro away
    have direct := (outside.2.2 _ eqs a.next a.fid away f code idx body
      a.args good pre a.input).1 a.budget obs a.world a.fuel a.oracle a.tape
    rcases direct with ⟨out,other,_⟩ | ⟨site,ticks,other,_⟩
    all_goals cases dispatch.symm.trans other
  · obtain ⟨site,ticks,dispatch,bad,entry⟩ := no
    rw [dispatch]
    exact ⟨rfl,Prefix.limitIff.mp bad,limited ⟨site,ticks,dispatch,bad,entry⟩⟩

#print axioms safe
end Makoto.S1.Cooperative.Network.Typed.Clock.Package
