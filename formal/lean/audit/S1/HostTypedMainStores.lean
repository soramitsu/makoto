import HostTypedMainProgress

/-! A depth-zero entry cannot initialize the machine. Otherwise every
    live store is accounted for, and inside the fuel envelope the next
    operation is valid or the caller sees its exact limit or handoff. -/
namespace Makoto.S1.Cooperative.Network.Typed.Clock.Package
open Schema Raw.Full Raw.Full.Goal HostLive
open HostLive.StaticFlow.CellStep Constructor Constructor.Entry
open HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC (actual)
open HostReserve.VC.Bound (threshold)
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 8192

variable {p : Schema.Program} {bs : List UInt8} {ids : List Nat}
    {obs : Machine.Obs} {f : Func} {code : Raw.Block} {a : HostBox.Request obs}
    {d : Driver obs} {drivers : Coverage.Drivers} {fid : Nat}

def Stores (bs : List UInt8) (p : Schema.Program) (a : HostBox.Request obs) (f : Func) : Prop :=
  (a.budget.depth = 0 ∧ Dispatch.read bs a = .ordinary (.rejected .limit 0 0)) ∨
  ∃ q store, Boot p a f q store ∧ Prefix.Accounted p a f q store ∧
    ∀ k z u, Live Raw.machine (HostReserve.engine obs a.oracle) p f a.budget k q
        (HostBox.start a f store) z u → k ≤ a.fuel →
      (k < a.fuel ∧ Advances p f a.budget a.oracle z u) ∨
      (∃ site ticks, Dispatch.read bs a = .ordinary (.rejected .limit site ticks) ∧
        Prefix.Cause p f a.budget a.oracle (a.fuel-k) z u site ticks) ∨
      (k < a.fuel ∧ ∃ r, Dispatch.read bs a = .handoff r ∧
        Hit p f a.budget a.oracle r ∧ z = r.ctrl ∧ u = r.data)

theorem stores [Meaning] (idx : p.fns[a.fid]? = some f)
    (safety : Safe bs p ids a f d) : Stores bs p a f := by
  unfold Safe at safety
  cases dispatch : Dispatch.read bs a with
  | ordinary answer =>
    cases answer with
    | success out =>
      rw [dispatch] at safety
      obtain ⟨run,_,⟨q,store,boot,_⟩,_⟩ := safety
      obtain ⟨deep,fn,init,prep⟩ := boot
      refine .inr ⟨q,store,⟨deep,fn,init,prep⟩,Prefix.accounted deep fn init prep,?_⟩
      simp only [HostReserve.enter,Nat.ne_of_gt deep,if_false,fn,init,prep] at run
      intro k z u path _
      exact .inl (returnedAdvances run path)
    | rejected why site ticks =>
      rw [dispatch] at safety
      obtain ⟨rfl,limit,_⟩ := safety
      rcases limit with ⟨zero,rfl,rfl⟩ | ⟨g,q,store,xs,y,t,deep,fn,init,prep,h⟩
      · exact .inl ⟨zero,dispatch⟩
      cases Option.some.inj (idx.symm.trans fn)
      obtain ⟨bound,trail,_,covered,account,_,_,cause,_⟩ := h
      refine .inr ⟨q,store,⟨deep,fn,init,prep⟩,account,?_⟩
      intro k z u path room
      rcases liveOrder path trail.live with ⟨lt,go⟩|⟨rfl,rfl,rfl⟩|⟨gt,_⟩
      · exact .inl ⟨Nat.lt_of_lt_of_le lt bound,.inl go⟩
      · exact .inr (.inl ⟨site,ticks,dispatch,cause⟩)
      · exact False.elim (Nat.not_lt_of_le (covered _ _ _ path room).1 gt)
  | handoff r =>
    rw [dispatch] at safety
    obtain ⟨_,_,_,q,store,opening,_⟩ := safety
    have boot : Boot p a f q store :=
      ⟨opening.depth,opening.function,opening.initial,opening.prepared⟩
    refine .inr ⟨q,store,boot,Prefix.accounted boot.1 boot.2.1 boot.2.2.1 boot.2.2.2,?_⟩
    intro k z u path _
    obtain ⟨hit,n,bound,arrival⟩ := opening.arrived
    rcases liveOrder path arrival with ⟨lt,go⟩|⟨rfl,rfl,rfl⟩|⟨_,d,go⟩
    · exact .inl ⟨Nat.lt_trans lt bound,.inl go⟩
    · exact .inr (.inr ⟨bound,r,dispatch,hit,rfl,rfl⟩)
    · cases hit.stopped.symm.trans go.1

#print axioms stores
end Makoto.S1.Cooperative.Network.Typed.Clock.Package
