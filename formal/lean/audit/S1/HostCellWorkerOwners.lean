import HostCellOwners
import HostCellDecisionBytes

/-! The worker releases the atomic handle before the mutex. This order
    differs from spawn refusal. Both drops preserve the parent's roots. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Owners
open Raw.Full SharedHeap SharedHeap.Schedule
open Mutex.Lifetime (initialTable)
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def afterAtomic (name : Nat → Nat) := initialTable 2
  [.active 17 [] ⟨name 2,Raw.Full.unit⟩,.active 1 [12] ⟨name 1,Raw.Full.unit⟩]

theorem workerDrops (name : Nat → Nat) (good : Good (forkedTable name)) :
    SharedHeap.drop (forkedTable name) 2 = some (afterAtomic name) ∧
    SharedHeap.drop (afterAtomic name) 1 = some (baseTable name) ∧
    (afterAtomic name).data = (forkedTable name).data ∧
    (baseTable name).data = (forkedTable name).data ∧
    Balance (forkedTable name) (baseTable name) (pair name) [] := by
  let mu : SharedHeap.Cell := ⟨name 1,Raw.Full.unit⟩
  let atom : SharedHeap.Cell := ⟨name 2,Raw.Full.unit⟩
  obtain ⟨a,first,h,_⟩ := releaseBalance (src := 2) (slot := 2) (xs := [17]) (c := atom)
    (rs := [.active 1 [12] mu]) good rfl
  have eq : a = afterAtomic name := Option.some.inj (first.symm.trans rfl)
  subst a
  obtain ⟨b,second,k,_⟩ := releaseBalance (src := 1) (slot := 1) (xs := [12]) (c := mu)
    (rs := [.active 17 [] atom]) h.kept.1 rfl
  have eq : b = baseTable name := Option.some.inj (second.symm.trans rfl)
  subst b
  refine ⟨first,second,rfl,rfl,h.kept.trans k.kept,fun id => ?_⟩
  have left := h.counts id
  have right := k.counts id
  have both : (pair name).count id = [mu.id].count id + [atom.id].count id :=
    List.count_append (l₁ := [mu.id]) (l₂ := [atom.id])
  simp only [List.count_nil] at left right ⊢
  omega

theorem workerUpdate {name : Nat → Nat} {pool : Table} {v : Start}
    (aligned : Aligned (view name) (forkedTable name) pool.tasks)
    (idx : 2 < pool.tasks.next) (live : pool.tasks.read 2 = some (.live 14 v))
    (held : (view name).stack v = pair name) :
    let done := pool.tasks.put 2 (some (.done 14 Raw.Full.unit))
    Update (view name) (forkedTable name) pool.tasks (baseTable name) done ∧
    Aligned (view name) (baseTable name) done ∧
    ∀ id, (view name).count done id = (pair name).count id := by
  intro done
  have step : Update (view name) (forkedTable name) pool.tasks (baseTable name) done := by
    refine Update.edit (i := 2) (dest := some (.done 14 Raw.Full.unit)) idx ?_
    rw [live]
    change Balance _ _ ((view name).stack v) []
    rw [held]
    exact (workerDrops name aligned.good).2.2.2.2
  have ok := (preserve aligned step).1
  exact ⟨step,ok,fun id => (ok.count id).symm⟩

#print axioms workerDrops
#print axioms workerUpdate
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Owners
