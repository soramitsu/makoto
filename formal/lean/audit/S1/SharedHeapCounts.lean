import SharedHeapMove

/-! Reference multiplicity of each issued allocation. An optional
    successful answer is already one live reference. A slot containing
    None does not own a reference. Distinct entries cannot share a cell
    identity even when their payload values are equal. -/
namespace Makoto.S1.Raw.Full.SharedHeap
set_option autoImplicit false
set_option maxHeartbeats 3000000

def Entry.refs : Entry → List Nat
  | .pending _ none => []
  | .pending _ (some c) => [c.id]
  | .active _ xs c => List.replicate (xs.length + 1) c.id

def State.refs (s : State) := s.cells.flatMap Entry.refs

variable {s t u : State} {src slot dst : Nat} {xs : List Nat} {c : Cell}
    {rs : List Entry} {old new later : List Nat}

private theorem referenced {id : Nat} (hit : id ∈ rs.flatMap Entry.refs) :
    id ∈ rs.flatMap Entry.ids := by
  obtain ⟨e,mem,found⟩ := List.mem_flatMap.mp hit
  apply List.mem_flatMap.mpr
  refine ⟨e,mem,?_⟩
  cases e with
  | pending i v => cases v <;> simp_all [Entry.refs,Entry.ids,Cell.ids]
  | active => simp_all [Entry.refs,Entry.ids,Cell.ids]

theorem activeCount (good : Good s)
    (pickOk : pick src s.cells = some (.active slot xs c,rs)) :
    s.refs.count c.id = xs.length + 1 := by
  obtain ⟨_,perm⟩ := selected pickOk
  have distinct := good.owners
  unfold State.books at distinct
  have all := (List.pairwise_append.mp (List.pairwise_append.mp distinct).1).2.1
  have only := (perm.flatMap_right Entry.ids).nodup_iff.mpr all
  simp only [List.flatMap_cons,Entry.ids,Cell.ids,List.cons_append,List.nodup_cons] at only
  have other : c.id ∉ rs.flatMap Entry.refs :=
    fun hit => only.1 (List.mem_append_right _ (referenced hit))
  rw [State.refs,← (perm.flatMap_right Entry.refs).count_eq]
  simp [Entry.refs,List.count_eq_zero.mpr other]

/-- Each local change records only its pre/post reference multisets.
    Unchanged tasks and suspended activations can be added to both sides. -/
structure Balance (s t : State) (old new : List Nat) : Prop where
  kept : Kept s t
  counts : ∀ id, t.refs.count id + old.count id = s.refs.count id + new.count id

theorem Balance.refl (good : Good s) (old : List Nat) : Balance s s old old :=
  ⟨⟨good,.refl _⟩,fun _ => rfl⟩

theorem Balance.trans (a : Balance s t old new) (b : Balance t u new later) :
    Balance s u old later := by
  refine ⟨a.kept.trans b.kept,fun id => ?_⟩
  have := a.counts id
  have := b.counts id
  omega

theorem Balance.frame (step : Balance s t old new) (other : List Nat) :
    Balance s t (old ++ other) (new ++ other) := by
  refine ⟨step.kept,fun id => ?_⟩
  have h := step.counts id
  simp only [List.count_append]
  omega

theorem Balance.reorder {before after : List Nat} (step : Balance s t old new)
    (p : before.Perm old) (q : after.Perm new) : Balance s t before after := by
  refine ⟨step.kept,fun id => ?_⟩
  rw [p.count_eq,q.count_eq]; exact step.counts id

theorem cloneBalance (good : Good s)
    (pickOk : pick src s.cells = some (.active slot xs c,rs))
    (freeDst : free s dst = true) (oracle : Heap.Oracle) :
    ∃ t, alias oracle s src dst = some t ∧ Balance s t [] [c.id] ∧
      t.refs.count c.id = s.refs.count c.id + 1 := by
  obtain ⟨ok,valid,books,_⟩ := cloned good pickOk freeDst oracle
  obtain ⟨_,perm⟩ := selected pickOk
  refine ⟨_,ok,⟨⟨valid,books⟩,?_⟩,?_⟩
  · intro id
    rw [State.refs,State.refs,← (perm.flatMap_right Entry.refs).count_eq]
    simp only [List.flatMap_cons,Entry.refs,List.count_append,List.count_replicate,
      List.count_nil,List.count_singleton,List.length_cons]
    split <;> omega
  · rw [State.refs,State.refs,← (perm.flatMap_right Entry.refs).count_eq]
    simp [Entry.refs,Nat.add_comm,Nat.add_left_comm]

theorem moveBalance (good : Good s)
    (pickOk : pick src s.cells = some (.active slot xs c,rs))
    (freeDst : free s dst = true) :
    ∃ t, move s src dst = some t ∧ Balance s t [c.id] [c.id] := by
  obtain ⟨ok,valid,books,_⟩ := moved good pickOk freeDst
  obtain ⟨hit,perm⟩ := selected pickOk
  refine ⟨_,ok,⟨valid,books⟩,fun id => ?_⟩
  rw [State.refs,State.refs,← (perm.flatMap_right Entry.refs).count_eq]
  simp [Entry.refs,List.length_erase_of_mem (show src ∈ slot :: xs from hit)]

theorem bindBalance (good : Good s)
    (pickOk : pick src s.cells = some (.pending src (some c),rs))
    (freeDst : free s dst = true) :
    ∃ t, expose s src dst = some t ∧ Balance s t [c.id] [c.id] := by
  obtain ⟨ok,valid,books,_⟩ := exposed good pickOk freeDst
  obtain ⟨_,perm⟩ := selected pickOk
  refine ⟨_,ok,⟨valid,books⟩,fun id => ?_⟩
  rw [State.refs,State.refs,← (perm.flatMap_right Entry.refs).count_eq]
  rfl

/-- The payload moves to retirement exactly on the last release.
    No assumption about which of the aliases was the oldest is needed. -/
theorem releaseBalance (good : Good s)
    (pickOk : pick src s.cells = some (.active slot xs c,rs)) :
    ∃ t, drop s src = some t ∧ Balance s t [c.id] [] ∧
      s.refs.count c.id = t.refs.count c.id + 1 ∧
      t.data.store.retired =
        (if s.refs.count c.id = 1 then c.ids else []) ++ s.data.store.retired := by
  obtain ⟨step,valid,books,_,paid,_⟩ := dropped good pickOk
  obtain ⟨hit,perm⟩ := selected pickOk
  have size : (rest src (.active slot xs c)).length = xs.length := by
    simp [rest,List.length_erase_of_mem (show src ∈ slot :: xs from hit)]
  have count : ∀ id, (remove s src (.active slot xs c) rs).refs.count id +
      [c.id].count id = s.refs.count id + [].count id := by
    intro id
    rw [State.refs,State.refs,← (perm.flatMap_right Entry.refs).count_eq]
    cases key : rest src (.active slot xs c) with
    | nil =>
      rw [key] at size
      simp [remove,key,retire,Entry.refs,← size,List.count_cons]
    | cons j js =>
      rw [key] at size
      simp only [remove,key,List.flatMap_cons,Entry.refs,List.count_append,
        List.count_replicate,List.count_singleton,List.count_nil,List.length_cons] at size ⊢
      split <;> omega
  refine ⟨_,step,⟨⟨valid,books⟩,count⟩,?_,?_⟩
  · simpa using (count c.id).symm
  · rw [paid,activeCount good pickOk]
    simp [Entry.ids,List.isEmpty_iff,← List.length_eq_zero_iff,size]

theorem allocateBalance {o : Schema.Operand} {x : Full.Value} {m : Store}
    {id : Nat} {ids : List Nat} (valid : Good s) (vacant : free s dst = true)
    (left : away s dst o = true) (read : readOperand s.data.store o = some (x,m))
    (stock : s.data.stock = id::ids) (oracle : Heap.Oracle) :
    ∃ t, allocate oracle s dst o = some t ∧ Balance s t [] (if oracle s.data.next then [id] else []) := by
  obtain ⟨step,post,books,_⟩ := allocated valid vacant left read stock oracle
  refine ⟨_,step,⟨post,books⟩,fun q => ?_⟩
  split <;> simp [State.refs,drawn,denied,Entry.refs,List.count_cons]

theorem dropPending {v : Option Cell} (good : Good s)
    (pickOk : pick src s.cells = some (.pending src v,rs)) :
    ∃ t, drop s src = some t ∧ Balance s t (Entry.pending src v).refs [] ∧
      t.data.store.retired = (Entry.pending src v).ids ++ s.data.store.retired := by
  obtain ⟨step,valid,books,_⟩ := dropped good pickOk
  obtain ⟨_,perm⟩ := selected pickOk
  refine ⟨_,step,⟨⟨valid,books⟩,fun id => ?_⟩,rfl⟩
  rw [State.refs,State.refs,← (perm.flatMap_right Entry.refs).count_eq]
  change (rs.flatMap Entry.refs).count id + _ = _ + _
  simp [Nat.add_comm]

end Makoto.S1.Raw.Full.SharedHeap
