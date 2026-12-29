import HostCellDrained

/-! Project the two aliases into the worker's slots. The allocation
    decisions preceding the fork are complete. Neither copying nor
    dropping the worker's handles issues a name or retires a payload. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Owners
open Raw.Full SharedHeap
open Mutex.Lifetime (initialTable)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def baseTable (name : Nat → Nat) := initialTable 2
  [.active 12 [] ⟨name 1,Raw.Full.unit⟩,.active 17 [] ⟨name 2,Raw.Full.unit⟩]

def firstTable (name : Nat → Nat) := initialTable 2
  [.active 1 [12] ⟨name 1,Raw.Full.unit⟩,.active 17 [] ⟨name 2,Raw.Full.unit⟩]

def forkedTable (name : Nat → Nat) := initialTable 2
  [.active 2 [17] ⟨name 2,Raw.Full.unit⟩,.active 1 [12] ⟨name 1,Raw.Full.unit⟩]

def remainingTable (name : Nat → Nat) := initialTable 2
  [.active 12 [] ⟨name 1,Raw.Full.unit⟩,.active 2 [17] ⟨name 2,Raw.Full.unit⟩]

/-- Removing root 2 puts the counter first. The caller still holds both cells. -/
def declinedTable (name : Nat → Nat) := initialTable 2
  [.active 17 [] ⟨name 2,Raw.Full.unit⟩,.active 12 [] ⟨name 1,Raw.Full.unit⟩]

theorem baseGood (name : Nat → Nat) (different : name 1 ≠ name 2) :
    Good (baseTable name) := by
  refine ⟨?_,?_,?_⟩
  · simp [baseTable,initialTable,SharedHeap.State.books,Store.inventory,Store.ids,
      Entry.ids,Cell.ids,Raw.Full.Value.owners,Raw.Full.Kind.owns,different]
  · change [12,17].Nodup
    decide
  · intro i mem
    change i ∈ [12,17] at mem
    simp at mem
    rcases mem with rfl|rfl <;> rfl

structure Copies (name : Nat → Nat) (o : Heap.Oracle) : Prop where
  good : Good (baseTable name)
  first : SharedHeap.alias o (baseTable name) 12 1 = some (firstTable name)
  second : SharedHeap.alias o (firstTable name) 17 2 = some (forkedTable name)
  grant : Balance (baseTable name) (forkedTable name) [name 1,name 2]
    ([name 1,name 2] ++ [name 1,name 2])
  dropOne : SharedHeap.drop (forkedTable name) 1 = some (remainingTable name)
  dropTwo : SharedHeap.drop (remainingTable name) 2 = some (declinedTable name)
  denial : Balance (forkedTable name) (declinedTable name)
    ([name 1,name 2] ++ [name 1,name 2]) [name 1,name 2]
  rollback : Balance (baseTable name) (declinedTable name) [name 1,name 2] [name 1,name 2]
  refs : (baseTable name).refs = [name 1,name 2]
  grantedRefs : (forkedTable name).refs.Perm ([name 1,name 2] ++ [name 1,name 2])
  declinedRefs : (declinedTable name).refs.Perm [name 1,name 2]
  resources : ∀ t ∈ [baseTable name,firstTable name,forkedTable name,remainingTable name,
      declinedTable name], Kept (baseTable name) t ∧ t.data = (baseTable name).data ∧
      t.data.next = 2 ∧ t.data.store.retired = []

theorem copies (name : Nat → Nat) (different : name 1 ≠ name 2) (o : Heap.Oracle) :
    Copies name o := by
  have good := baseGood name different
  let m : Cell := ⟨name 1,Raw.Full.unit⟩
  let a : Cell := ⟨name 2,Raw.Full.unit⟩
  obtain ⟨u,first,b1,_⟩ := cloneBalance (src := 12) (slot := 12) (xs := []) (c := m)
    (rs := [.active 17 [] a]) (dst := 1) good rfl rfl o
  have eq : u = firstTable name := Option.some.inj (first.symm.trans rfl)
  subst u
  obtain ⟨v,second,b2,_⟩ := cloneBalance (src := 17) (slot := 17) (xs := []) (c := a)
    (rs := [.active 1 [12] m]) (dst := 2) b1.kept.1 rfl rfl o
  have eq : v = forkedTable name := Option.some.inj (second.symm.trans rfl)
  subst v
  obtain ⟨x,dropOne,b3,_⟩ := releaseBalance (src := 1) (slot := 1) (xs := [12]) (c := m)
    (rs := [.active 2 [17] a]) b2.kept.1 rfl
  have eq : x = remainingTable name := Option.some.inj (dropOne.symm.trans rfl)
  subst x
  obtain ⟨y,dropTwo,b4,_⟩ := releaseBalance (src := 2) (slot := 2) (xs := [17]) (c := a)
    (rs := [.active 12 [] m]) b3.kept.1 rfl
  have eq : y = declinedTable name := Option.some.inj (dropTwo.symm.trans rfl)
  subst y
  have added : Balance (baseTable name) (forkedTable name) [] [name 1,name 2] :=
    (b1.trans (b2.frame [name 1])).reorder (.refl _) (.swap _ _ [])
  have grant := added.frame [name 1,name 2]
  have denial := ((b3.frame [name 2]).trans b4).frame [name 1,name 2]
  have rollback := grant.trans denial
  refine ⟨good,first,second,grant,dropOne,dropTwo,denial,rollback,rfl,?_,?_,?_⟩
  · apply List.perm_iff_count.mpr
    intro id
    have same := grant.counts id
    change (forkedTable name).refs.count id + [name 1,name 2].count id =
      [name 1,name 2].count id + _ at same
    omega
  · exact .swap _ _ []
  · intro t mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact ⟨⟨good,.refl _⟩,rfl,rfl,rfl⟩
    · exact ⟨b1.kept,rfl,rfl,rfl⟩
    · exact ⟨grant.kept,rfl,rfl,rfl⟩
    · exact ⟨grant.kept.trans b3.kept,rfl,rfl,rfl⟩
    · exact ⟨rollback.kept,rfl,rfl,rfl⟩

#print axioms baseGood
#print axioms copies
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Owners
