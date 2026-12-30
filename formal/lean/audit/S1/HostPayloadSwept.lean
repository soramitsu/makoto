import HostPayloadSweep
import HostPayloadInventory

/-! Closing the last alias retires the allocation name and all nested
    owners exactly once. The retirement list can change order, but its
    multiset is independent of the drop order. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {s t u : State} {order : List Nat} {i : Nat}

structure Closed (s t : State) : Prop where
  kept : Kept s t
  clear : t.cells = []
  next : t.data.next = s.data.next
  supply : t.data.stock = s.data.stock
  values : t.data.store.locals = s.data.store.locals
  tickets : t.data.store.tickets = s.data.store.tickets
  paid : t.data.store.retired.Perm (s.data.store.retired ++ s.cells.flatMap Entry.ids)

theorem closes (good : Good s) (ok : run s order = some t) (gone : t.cells = []) :
    Closed s t := by
  obtain ⟨kept,_,n,supply,l,tickets⟩ := ledger good ok
  refine ⟨kept,gone,n,supply,l,tickets,List.perm_iff_count.mpr ?_⟩
  intro id
  have h := List.perm_iff_count.mp kept.2 id
  simp only [State.books,Store.inventory,Store.ids,l,gone,List.flatMap_nil,supply,
    List.count_append,List.count_nil] at h ⊢
  omega

theorem unique (good : Good s) {other : List Nat} (first : order.Perm s.roots)
    (second : other.Perm s.roots) :
    ∃ t u, run s order = some t ∧ run s other = some u ∧ Closed s t ∧ Closed s u ∧
      t.data.store.retired.Perm u.data.store.retired := by
  obtain ⟨t,ok,gone⟩ := total good first
  obtain ⟨u,ok',gone'⟩ := total good second
  have a := closes good ok gone
  have b := closes good ok' gone'
  exact ⟨t,u,ok,ok',a,b,a.paid.trans b.paid.symm⟩

theorem drain {Q V : Type} {p : Tasks.Pool Q V} {v : View Q V}
    {read : Tasks.Cell V → List Nat} (owned : Payload.Holds v read s p)
    (all : order.Perm s.roots) :
    ∃ t, run s order = some t ∧ Closed s t ∧
      Balance s t (Payload.Inventory.inspect v read p) [] := by
  obtain ⟨t,ok,gone⟩ := total owned.good all
  have done := closes owned.good ok gone
  refine ⟨t,ok,done,done.kept,fun id => ?_⟩
  have counted := Payload.Inventory.counted.mpr owned.counts
  have perm : (Payload.Inventory.inspect v read p).Perm s.refs := by
    apply List.Perm.symm
    simpa [Payload.Inventory.balanced] using counted
  rw [List.perm_iff_count.mp perm id]
  simp [State.refs,gone]

#print axioms closes
#print axioms unique
#print axioms drain
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep
