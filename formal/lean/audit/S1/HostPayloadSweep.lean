import HostCellLifetime

/-! A final sweep is a list of the existing SharedHeap drops.
    It can use any order of the current roots, including the secondary
    aliases of an active entry and both kinds of optional answer. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

variable {s t u : State} {order : List Nat} {i : Nat}

def run : State → List Nat → Option State
  | a,[] => some a
  | a,j::js => (drop a j).bind fun b => run b js

theorem found (mem : i ∈ s.roots) : ∃ e rs, pick i s.cells = some (e,rs) := by
  unfold State.roots at mem
  generalize s.cells = es at *
  induction es with
  | nil => contradiction
  | cons e es ih =>
    rw [pick]
    split
    · exact ⟨_,_,rfl⟩
    · rename_i miss
      simp only [List.flatMap_cons,List.mem_append] at mem
      obtain ⟨a,rs,ok⟩ := ih (mem.resolve_left miss)
      exact ⟨a,e::rs,by rw [ok]; rfl⟩

theorem empty : s.roots = [] ↔ s.cells = [] := by
  unfold State.roots
  cases s.cells with
  | nil => exact iff_of_true rfl rfl
  | cons e es => cases e <;> simp [Entry.roots]

theorem total (good : Good s) (all : order.Perm s.roots) :
    ∃ t, run s order = some t ∧ t.cells = [] := by
  induction order generalizing s with
  | nil => exact ⟨s,rfl,empty.mp (List.perm_nil.mp all.symm)⟩
  | cons i order ih =>
    obtain ⟨e,rs,hit⟩ := found (all.mem_iff.mp (.head order))
    obtain ⟨go,valid,_,roots,_⟩ := dropped good hit
    obtain ⟨t,done,gone⟩ := ih valid (List.Perm.cons_inv (all.trans roots.symm))
    exact ⟨t,by rw [run,go]; exact done,gone⟩

theorem ledger (good : Good s) (ok : run s order = some t) :
    Kept s t ∧ (order ++ t.roots).Perm s.roots ∧
    t.data.next = s.data.next ∧ t.data.stock = s.data.stock ∧
    t.data.store.locals = s.data.store.locals ∧ t.data.store.tickets = s.data.store.tickets := by
  induction order generalizing s with
  | nil =>
    cases ok
    exact ⟨⟨good,.refl _⟩,.refl _,rfl,rfl,rfl,rfl⟩
  | cons i order ih =>
    rw [run] at ok
    obtain ⟨b,op,next⟩ := Option.bind_eq_some_iff.mp ok
    cases h : pick i s.cells with
    | none => simp [drop,h] at op
    | some pair =>
      obtain ⟨e,rs⟩ := pair
      obtain ⟨go,valid,books,roots,_,step,stock⟩ := dropped good h
      cases Option.some.inj (go.symm.trans op)
      obtain ⟨kept,tail,n,stk,l,lo⟩ := ih valid next
      refine ⟨Kept.trans ⟨valid,books⟩ kept,((tail.cons i).trans roots),n.trans step,
        stk.trans stock,l.trans ?_,lo.trans ?_⟩ <;> unfold remove <;> split <;> rfl

theorem complete (good : Good s) :
    (∃ t, run s order = some t ∧ t.cells = []) ↔ order.Perm s.roots := by
  refine ⟨?_,total good⟩
  rintro ⟨t,ok,gone⟩
  have p := (ledger good ok).2.1
  rwa [empty.mpr gone,List.append_nil] at p

#print axioms found
#print axioms empty
#print axioms total
#print axioms ledger
#print axioms complete
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime.Sweep
