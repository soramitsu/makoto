import HostProjectedInventory

/-! Restore the concrete parent activation. Shared views, suspended
    callers and the host tape have their old values. Only a granted
    growth consumes a stock name. -/
namespace Makoto.S1.HostReserve.Projected
open Schema Raw Full HostLive
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {st mid u : Static.St} {s h t : Store}
    {k : StmtKind} {dst i fresh : Nat} {q : Schema.Place} {o : Schema.Operand}

open HostBox
variable {obs : Machine.Obs} {m : HostBox.Memory obs}
    {r : Plan} {x : Input} {d : Decision} {ids : List Nat}

def deliver (m : HostBox.Memory obs) (t : Store) (d : Decision)
    (ids : List Nat) : HostBox.Memory obs :=
  commit m ⟨t,m.next + d.asked.toNat,if d.grew then ids else m.stock⟩

theorem transfer (a : Site) (oracle : Heap.Oracle) (stock : m.stock = fresh::ids) (t : Store) :
    let result := deliver m t (choose a (oracle m.next)) ids
    BoxOracle.Flow oracle (box m) (box result) ∧ m.stock.length ≤ result.stock.length+1 :=
  HostReserve.flow a oracle stock

theorem Wrote.stable (write : Wrote m.host.calls.live.store t r x d fresh)
    (clear : HostBox.clear m.host.calls r.call = true) :
    ∀ j ∈ m.host.calls.live.views, t.locals[j]? = m.host.calls.live.store.locals[j]? := by
  intro j view
  have out := Calls.outsideViews clear j view
  simp only [Plan.call,Calls.touched,Calls.claimed,Option.toList_some,List.flatMap_cons,
    List.cons_append,List.nil_append,List.mem_cons,not_or] at out
  exact write.slots.2.1 j out.1 out.2.1

theorem Wrote.frame (write : Wrote m.host.calls.live.store t r x d fresh)
    (closed : Static.Closed p f)
    (live : StaticSite.Frame p f (Calls.viewsOf f) st m.host.calls)
    (model : Static.Models p f u t) (ids : List Nat) :
    StaticSite.Frame p f (Calls.viewsOf f) u (deliver m t d ids).host.calls := by
  refine ⟨live.active,live.shared,?_,model,write.tickets live.tickets⟩
  have shape := live.shape
  simp only [Calls.shape,Calls.State.acts,deliver,commit,Machine.put,
    List.all_cons,live.active,Bool.and_eq_true] at shape ⊢
  exact ⟨Static.shaped closed model,shape.2⟩

theorem Access.kept (access : Access m.host.calls.live.store r x)
    (clear : HostBox.clear m.host.calls r.call = true)
    (write : Wrote m.host.calls.live.store t r x d fresh)
    (stock : m.stock = fresh::ids) (oracle : Heap.Oracle) :
    Kept (HostReserve.engine obs oracle) m {data := deliver m t d ids} := by
  have len : t.locals.length = m.host.calls.live.store.locals.length := by
    obtain ⟨_,_,_,_,put,out,rfl⟩ := write
    obtain ⟨_,rfl⟩ := Static.replaced out
    obtain ⟨_,rfl⟩ := Static.replaced put
    simp
  constructor
  · intro i
    have counts : t.inventory.count i + (if d.grew then ids else m.stock).count i =
        m.host.calls.live.store.inventory.count i + m.stock.count i := by
      rw [stock]
      simpa only [List.count_append] using (access.stock write ids).count_eq i
    have active := Calls.kept (a := i) (x := m.host.calls.live) len (write.stable clear) counts
    change ((HostBox.engine obs oracle).books (deliver m t d ids)).count i +
      (emitted (HostBox.engine obs oracle) none).count i = ((HostBox.engine obs oracle).books m).count i
    simp only [HostBox.books,deliver,commit,Machine.put,List.count_append,Calls.booksCount,
      Calls.State.acts,Calls.totalCons,emitted,List.count_nil,Nat.add_zero]
    omega
  refine ⟨dead (x.site r) d,?_⟩
  simp only [HostReserve.engine,HostBox.engine,Machine.engine,Calls.engine,deliver,
    commit,Machine.put,Calls.State.acts,List.flatMap_cons,write.slots.2.2.1,List.append_assoc]

#print axioms transfer
#print axioms Wrote.stable
#print axioms Wrote.frame
#print axioms Access.kept
end Makoto.S1.HostReserve.Projected
