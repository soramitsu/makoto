import HostTypedRejoinWrite

/-! Separate the live inventory from retirement. The result's own names
    re-enter the parent as live names. The worker's consumed names are
    retired, and no name is counted twice. -/
namespace Makoto.S1.Cooperative.Network.Typed.Rejoin
open Schema Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

variable {s : Calls.State} {f : Func} {dst : Nat} {ty : Schema.Ty}

theorem Slot.localOwners (h : Slot f s dst ty) (out : Calls.Good) :
    (write s dst out).live.ids.Perm (out.value.owners ++ s.live.ids) := by
  apply List.perm_iff_count.mpr
  intro a
  have count := Raw.Full.setCount (w := out.value) a h.empty
  change (((write s dst out).live.store.locals).flatMap Raw.Full.Value.owners).count a +
      Raw.Full.empty.owners.count a =
    (s.live.store.locals.flatMap Raw.Full.Value.owners).count a + out.value.owners.count a at count
  rw [show Raw.Full.empty.owners = [] by simp [Raw.Full.Value.owners,Raw.Full.Kind.owns],List.count_nil,Nat.add_zero,
    Calls.splitCount (views := s.live.views) (n := 0),
    Calls.splitCount (xs := s.live.store.locals) (views := s.live.views) (n := 0),
    h.shared out] at count
  rw [List.count_append]
  change (Calls.seen s.live.views 0 (write s dst out).live.store.locals).count a =
    out.value.owners.count a + (Calls.seen s.live.views 0 s.live.store.locals).count a
  omega

theorem Slot.owned (h : Slot f s dst ty) (out : Calls.Good) :
    (Calls.engine.owned (write s dst out)).Perm (out.value.owners ++ Calls.engine.owned s) := by
  simp only [Calls.engine,Calls.State.acts,List.flatMap_cons,← List.append_assoc]
  exact (h.localOwners out).append (List.Perm.refl _)

theorem gone (s : Calls.State) (dst : Nat) (out : Calls.Good) :
    Calls.engine.gone (write s dst out) = Calls.engine.gone out.memory ++ Calls.engine.gone s := by
  simp only [Calls.engine,Calls.State.acts,write,Spawn.after,List.flatMap_cons,List.append_assoc]

theorem Slot.books (h : Slot f s dst ty) (out : Calls.Good) :
    (Calls.engine.books (write s dst out)).Perm
      (Calls.engine.books s ++ (out.value.owners ++ Calls.engine.gone out.memory)) := by
  apply List.perm_iff_count.mpr
  intro a
  have living := List.perm_iff_count.mp (h.owned out) a
  simp only [Engine.books,gone,List.count_append] at living ⊢
  omega

#print axioms Slot.localOwners
#print axioms Slot.owned
#print axioms gone
#print axioms Slot.books
end Makoto.S1.Cooperative.Network.Typed.Rejoin
