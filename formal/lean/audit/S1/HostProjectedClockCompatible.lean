import HostProjectedLengthAdmission
import HostTypedClockEntry

/-! A projected reserve consumes a heap decision. It cannot be
    decoded as a scheduler command or a host-clock request. The remaining
    steps use the allocating host engine's original proof. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Projection
open Schema HostLive HostReserve
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {C : Type} {obs : Machine.Obs} {cur : Raw.Cursor C}
    {p : Schema.Program} {f : Func} {b : Raw.Budget}
    {a : HostBox.Request obs} {out : Output obs} {log : Result Raw.Window obs}
    {codes : Codes Raw.Full.Value} {seed : Seed} {bs : List UInt8}
    {oracle : HostBox.Oracle} {s : HostBox.Memory obs} {op : StmtKind}
    {n : Nat} {q : Raw.Config C}

theorem tag {x : Stmt} (marked : HostReserve.marked p x.kind = true) :
    Network.decode p x = .ordinary ∧ Machine.check p s.host.calls x.kind = none := by
  have heap : Network.decode p x = .ordinary ∧ Machine.marked p x.kind = false := by
    cases kind : x.kind <;> try simp [HostReserve.marked,kind] at marked
    case Call dst target args ghosts =>
      cases target with
      | Fn i =>
        cases found : p.fns[i]? with
        | none => simp [found] at marked
        | some decl =>
          simp only [found,Option.bind_some] at marked
          simp only [Network.decode,Machine.marked,kind,found,Option.bind_some]
          cases hit : decl.intrinsic with
          | none => simp [hit] at marked
          | some op =>
            cases op <;> simp [hit] at marked
            cases decl.body <;> exact ⟨rfl,rfl⟩
  refine ⟨heap.1,?_⟩
  cases check : Machine.check p s.host.calls x.kind with
  | none => rfl
  | some y =>
    obtain ⟨g,a⟩ := y
    have no := heap.2
    rw [(Machine.called check).1] at no
    contradiction

theorem compatible (obs : Machine.Obs) (oracle : HostBox.Oracle) :
    Compatible (Projected.engine obs oracle) HostBox.Memory.host := by
  refine ⟨Projected.lawful obs oracle,?_⟩
  intro p f s x d ok
  change Projected.perform oracle p s x.kind = .ok d at ok
  unfold Projected.perform at ok
  split at ok
  · rename_i yes
    exact .inr (tag (Bool.and_eq_true_iff.mp yes).1)
  exact (allocating obs oracle).statement p f s x d ok

#print axioms tag
#print axioms compatible
end Makoto.S1.Cooperative.Network.Typed.Clock.Projection
