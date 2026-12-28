import HostCellDenial

/-! The external ownership projection reserves only the setup slots.
    It erases ordinary payloads and never copies the host heap or the
    scheduler's cells. A wrapper name can be any external identifier.
    Unit marks that the reference has no nested owners in this table.
    Registry payloads stay in Tasks.Pool, including on denial. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Lifetime
open Raw.Full SharedHeap
open SharedHeap.Schedule (Aligned)
open SharedHeap.Schedule.Lifetime (Drained drainNone drainOne)
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle} {name : Nat → Nat}

/-- The first refusal follows one draw. The second follows two and
    holds the first registered mutex. Check the rest of the frame before
    projecting the live and pending entries into the setup table. -/
def inspect (name : Nat → Nat) (q : Start) : Option SharedHeap.State := do
  guard ((List.range 48).all fun i => i == 9 || i == 12 || i == 14 || (q.aux i).isNone)
  let entries ← match q.data.next,q.aux 9,q.aux 12,q.aux 14 with
    | 1,some (.optional none),none,none => some [Entry.pending 9 none]
    | 2,none,some (.shared (.mutex 1)),some (.optional none) =>
      some [.pending 14 none,.active 12 [] ⟨name 1,Raw.Full.unit⟩]
    | 1,none,none,none | 2,none,none,none => some []
    | _,_,_,_ => none
  return ⟨⟨⟨List.replicate 18 Raw.Full.empty,[],[]⟩,q.data.next,[]⟩,entries⟩

/-- A successful denial projection accounts for every wrapper in the
    checked frame window, even without a premise of scheduler reachability. -/
theorem inspectedRefs {q : Start} {a : SharedHeap.State}
    (ok : inspect name q = some a) : a.refs = (owners name).stack q := by
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
    Option.pure_def] at ok
  obtain ⟨_,clear,read⟩ := ok
  let atSlot (i : Nat) := if i = 9 then q.aux 9 else if i = 12 then q.aux 12
    else if i = 14 then q.aux 14 else none
  have same : (owners name).stack q =
      (List.range 48).flatMap (fun i => refs name (atSlot i)) := by
    simp only [owners,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i mem
    have free := List.all_eq_true.mp clear i mem
    by_cases h9 : i = 9
    · subst i; rfl
    by_cases h12 : i = 12
    · subst i; rfl
    by_cases h14 : i = 14
    · subst i; rfl
    have empty : q.aux i = none := by simpa [h9,h12,h14] using free
    simp only [atSlot,if_neg h9,if_neg h12,if_neg h14,empty]
  rw [same]
  unfold atSlot
  split at read <;> try contradiction
  all_goals
    rename_i hnext h9 h12 h14
    simp only [Option.bind_some,Option.some.injEq] at read
    rw [← read,h9,h12,h14]
    rfl

#print axioms inspectedRefs

def initialTable (n : Nat) (entries : List Entry) : SharedHeap.State :=
  ⟨⟨⟨List.replicate 18 Raw.Full.empty,[],[]⟩,n,[]⟩,entries⟩

private theorem goodFirst : Good (initialTable 1 [.pending 9 none]) := by
  refine ⟨?_,?_,?_⟩
  · simp [initialTable,SharedHeap.State.books,Store.inventory,Store.ids,
      Entry.ids,Raw.Full.Value.owners,Raw.Full.Kind.owns]
  · change [9].Nodup
    simp
  · intro i mem
    cases List.mem_singleton.mp (show i ∈ [9] from mem)
    rfl

private theorem goodSecond (id : Nat) :
    Good (initialTable 2 [.pending 14 none,.active 12 [] ⟨id,Raw.Full.unit⟩]) := by
  refine ⟨?_,?_,?_⟩
  · simp [initialTable,SharedHeap.State.books,Store.inventory,Store.ids,
      Entry.ids,Cell.ids,Raw.Full.Value.owners,Raw.Full.Kind.owns]
  · change [14,12].Nodup
    decide
  · intro i mem
    change i ∈ [14,12] at mem
    simp at mem
    rcases mem with rfl|rfl <;> rfl

/-- The same accounting conclusion holds for any aligned ownership
    table with the actual pending and active entries in these slots. -/
theorem declinedAt (h : Ready p s) (no : o 0 = false)
    {a : SharedHeap.State} {rest : List Entry}
    (aligned : Aligned (owners name) a (s.first.pool o).tasks)
    (pending : SharedHeap.pick 9 a.cells = some (.pending 9 none,rest)) :
    a.refs = [] ∧ ∃ t, SharedHeap.drop a 9 = some t ∧ t.data = a.data ∧ Drained a t [] :=
  drainNone aligned (firstCounts h no name) pending

theorem failedAt (h : Ready p s) (pass : o 0 = true) (no : o 1 = false)
    {a : SharedHeap.State} {rest tail : List Entry} {slot : Nat} {other : List Nat}
    {payload : Raw.Full.Value}
    (aligned : Aligned (owners name) a (s.post o).tasks)
    (pending : SharedHeap.pick 14 a.cells = some (.pending 14 none,rest))
    (held : SharedHeap.pick 12 rest = some (.active slot other ⟨name 1,payload⟩,tail)) :
    a.refs = [name 1] ∧ ∃ u t,
      SharedHeap.drop a 14 = some u ∧ u.data = a.data ∧ u.refs = [name 1] ∧
      SharedHeap.drop u 12 = some t ∧
      t.data.store.retired = (name 1 :: payload.owners) ++ a.data.store.retired ∧
      Drained a t [name 1] :=
  drainOne aligned (secondCounts h pass no name) pending held

theorem declined (h : Ready p s) (no : o 0 = false) (name : Nat → Nat) :
    Exit p o s (s.first.pool o) (s.first.sent o) (s.declined o) .mutex ∧
    (s.first.pool o).cells.next = 2 ∧ (s.first.pool o).cells.read 2 = none ∧
    ∃ a t, inspect name (s.first.sent o) = some a ∧
      Aligned (owners name) a (s.first.pool o).tasks ∧
      SharedHeap.drop a 9 = some t ∧ t.data = a.data ∧
      Drained a t [] ∧ t.cells = [] ∧ inspect name (s.declined o) = some t := by
  obtain ⟨exit,size,noneAt⟩ := firstExit h no
  let a := initialTable 1 [.pending 9 none]
  have ok : Aligned (owners name) a (s.first.pool o).tasks :=
    ⟨goodFirst,fun id => (firstCounts h no name id).symm⟩
  obtain ⟨_,t,step,same,done⟩ := declinedAt h no ok (rest := []) rfl
  have eq : t = initialTable 1 [] := by
    exact Option.some.inj (step.symm.trans rfl)
  subst t
  refine ⟨exit,size,noneAt,a,_,?_,ok,step,same,done,rfl,?_⟩
  · unfold inspect
    rw [(firstSlots h no).1,(h.first.options o).2.2.2.1]
    rfl
  · unfold inspect
    rw [exit.aux,(h.early no).2.2.2]
    rfl

theorem failed (h : Ready p s) (pass : o 0 = true) (no : o 1 = false) (name : Nat → Nat) :
    Exit p o s (s.post o) (s.sent o) (s.failed o) .atomic ∧
    (s.post o).cells.next = 3 ∧
    (s.post o).cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ ∧
    ∃ a u t z, inspect name (s.sent o) = some a ∧
      Aligned (owners name) a (s.post o).tasks ∧
      SharedHeap.drop a 14 = some u ∧ u.refs = [name 1] ∧
      SharedHeap.drop u 12 = some t ∧ Drained a t [name 1] ∧
      t.data.store.retired = [name 1] ∧ t.cells = [] ∧
      inspect name (s.failed o) = some z ∧ z.cells = t.cells ∧ z.refs = t.refs ∧
      z.data.next = t.data.next := by
  obtain ⟨exit,size,resident⟩ := secondExit h pass no
  let c : Cell := ⟨name 1,Raw.Full.unit⟩
  let a := initialTable 2 [.pending 14 none,.active 12 [] c]
  have ok : Aligned (owners name) a (s.post o).tasks :=
    ⟨goodSecond _,fun id => (secondCounts h pass no name id).symm⟩
  obtain ⟨_,u,t,step,same,one,drop,retired,done⟩ := failedAt h pass no ok
    (rest := [.active 12 [] c]) (slot := 12) (other := []) (payload := Raw.Full.unit)
    (tail := []) rfl rfl
  have eq : u = initialTable 2 [.active 12 [] c] := Option.some.inj (step.symm.trans rfl)
  subst u
  have out : t = retire (initialTable 2 [.active 12 [] c]) c.ids [] :=
    Option.some.inj (drop.symm.trans rfl)
  have retired' : t.data.store.retired = [name 1] := by
    rw [retired]
    simp [Raw.Full.Value.owners,Raw.Full.Kind.owns,a,initialTable]
  subst t
  refine ⟨exit,size,resident,a,_,_,initialTable 2 [],?_,ok,step,one,drop,done,retired',rfl,?_,rfl,rfl,rfl⟩
  · unfold inspect
    rw [(secondSlots h pass no).1,(h.atomic pass).2.2.2]
    rfl
  · unfold inspect
    rw [exit.aux,(h.fail pass no).2.2.2.2]
    rfl

#print axioms declinedAt
#print axioms failedAt
#print axioms declined
#print axioms failed
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Lifetime
