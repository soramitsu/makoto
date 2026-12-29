import HostCellEntryGoals

/-! Every ordinary prefix before publication accounts for exactly the
    linear identities of the arguments and the grants already made.
    Include saved callers and retired identities, and cancel unused stock. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {obs : Machine.Obs} {b : Raw.Budget}
    {a : HostBox.Request obs} {o : Heap.Oracle} {q : Node obs} {n k : Nat}
    {c : Raw.Config Raw.Window} {s : HostBox.Memory obs} {bs : List UInt8} {t : Store}

structure Inventory (a : HostBox.Request obs) (f : Func) (t : Store) (s : HostBox.Memory obs) : Prop where
  cursor : a.next ≤ s.next
  distinct : (Calls.engine.books s.host.calls ++ s.stock).Nodup
  count : ∃ ids, (HostBox.start a f t).stock = ids ++ s.stock ∧
    BoxOracle.grants a.oracle s.next = BoxOracle.grants a.oracle a.next + ids.length ∧
    (Calls.engine.books s.host.calls).Perm (Calls.seen (Calls.viewsOf f) 0 a.args ++ ids)

variable {u : HostBox.Memory obs} {z : Raw.Config Raw.Window}

theorem Opening.inventory (h : Opening p a q f c t)
    (path : Live Raw.machine (engine obs a.oracle) p f a.budget n c (HostBox.start a f t) z u) :
    Inventory a f t u ∧ n + Raw.rank a.budget z ≤ Raw.rank a.budget c := by
  have init := Calls.bootFirst (fid := a.fid) (b := a.budget) (input := a.input) h.prepared
  have unique : ((engine obs a.oracle).books (HostBox.start a f t)).Nodup :=
    HostBox.fresh (by rw [init.1]; exact init.2) a.oracle a.next a.fuel
  have shape : (engine obs a.oracle).shape p f (HostBox.start a f t) = true := by
    change Calls.engine.shape p f (Calls.boot f a.fid t a.budget a.input) = true
    rw [Calls.bootShape h.function]
    exact (Calls.prepared h.prepared).2.2.2.2.2
  obtain ⟨⟨_,perm,nodup,_⟩,bound,_⟩ := preserved (HostReserve.lawful obs a.oracle) path shape unique
  obtain ⟨le,ids,stock,count⟩ := prefixFlow path
  change (HostBox.start a f t).stock = ids ++ u.stock at stock
  rw [HostReserve.books,HostReserve.books,stock,← List.append_assoc] at perm
  rw [HostReserve.books] at nodup
  refine ⟨⟨le,nodup,ids,stock,count,?_⟩,bound⟩
  rw [← init.1]
  apply List.perm_iff_count.mpr
  intro i
  have eq := List.perm_iff_count.mp perm i
  rw [List.count_append,List.count_append (l₁ := Calls.engine.books (HostBox.start a f t).host.calls ++ ids)] at eq
  exact Nat.add_right_cancel eq

theorem Opening.owners (h : Opening p a q f c t) : Inventory a f t q.data := by
  obtain ⟨_,_,_,path⟩ := h.arrived
  exact (h.inventory path).1

#print axioms Opening.inventory
#print axioms Opening.owners

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry
