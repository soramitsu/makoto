import SharedHeapTasks

/-! Final reference accounting for denied shared wrappers. Discarding
    the empty optional changes no reference count. Releasing a prior
    grant retires its external owners exactly on the last reference.
    These lemmas concern the ownership table, with no change to the
    task registry or to the ordinary allocator's supply of names. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime
set_option autoImplicit false
set_option maxHeartbeats 3000000

variable {Q V : Type} {s t : State} {a : Tasks.Table (Tasks.Thread Q V)}
    {v : View Q V} {src prior slot : Nat} {rs more : List Entry} {c : Cell}
    {others xs : List Nat}

theorem emptyRefs (gone : s.refs = []) :
    ∀ entry ∈ s.cells, ∃ i, entry = .pending i none := by
  intro entry mem
  have refs := List.flatMap_eq_nil_iff.mp (show s.cells.flatMap Entry.refs = [] from gone) entry mem
  cases entry with
  | pending i x =>
    cases x with
    | none => exact ⟨i,rfl⟩
    | some => contradiction
  | active => simp [Entry.refs] at refs

theorem measured (aligned : Aligned v s a) (counts : ∀ id, v.count a id = xs.count id) :
    s.refs.Perm xs :=
  List.perm_iff_count.mpr (fun id => (aligned.count id).trans (counts id))

/-- The order of the remaining entries can change at a lookup. -/
theorem discard (good : Good s) (absent : pick src s.cells = some (.pending src none,rs)) :
    ∃ u, drop s src = some u ∧ u.cells = rs ∧ u.data = s.data ∧
      Balance s u [] [] ∧ u.refs.Perm s.refs := by
  obtain ⟨u,step,balance,_⟩ := dropPending good absent
  have exactState : u = retire s [] rs := by
    simp only [drop,absent,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Option.some.injEq] at step
    exact step.symm
  refine ⟨u,step,by rw [exactState]; rfl,by rw [exactState]; rfl,balance,?_⟩
  exact List.perm_iff_count.mpr (fun id => by simpa [Entry.refs] using balance.counts id)

/-- Other owners can remain live. Retirement here is the existing
    SharedHeap bookkeeping operation, without a scheduler action. -/
theorem last (good : Good s)
    (live : pick prior s.cells = some (.active slot others c,rs))
    (one : s.refs.count c.id = 1) :
    ∃ u, drop s prior = some u ∧ Balance s u [c.id] [] ∧
      u.refs.count c.id = 0 ∧
      (∀ id, id ≠ c.id → u.refs.count id = s.refs.count id) ∧
      u.data.store.retired = c.ids ++ s.data.store.retired := by
  obtain ⟨u,step,balance,count,retired⟩ := releaseBalance good live
  refine ⟨u,step,balance,by omega,?_,by simpa [one] using retired⟩
  intro id ne
  simpa [ne,Ne.symm ne] using balance.counts id

structure Drained (s t : State) (before : List Nat) : Prop where
  transfer : Balance s t before []
  zero : t.refs = []
  slots : ∀ entry ∈ t.cells, ∃ i, entry = .pending i none

theorem drainNone (aligned : Aligned v s a) (counts : ∀ id, v.count a id = 0)
    (absent : pick src s.cells = some (.pending src none,rs)) :
    s.refs = [] ∧ ∃ u, drop s src = some u ∧ u.data = s.data ∧ Drained s u [] := by
  have empty := List.perm_nil.mp (measured (xs := []) aligned counts)
  obtain ⟨u,step,_,same,balance,refs⟩ := discard aligned.good absent
  rw [empty] at refs
  have gone := List.perm_nil.mp refs
  exact ⟨empty,u,step,same,balance,gone,emptyRefs gone⟩

theorem drainOne (aligned : Aligned v s a) (counts : ∀ id, v.count a id = [c.id].count id)
    (absent : pick src s.cells = some (.pending src none,rs))
    (live : pick prior rs = some (.active slot others c,more)) :
    s.refs = [c.id] ∧ ∃ u w,
      drop s src = some u ∧ u.data = s.data ∧ u.refs = [c.id] ∧
      drop u prior = some w ∧ w.data.store.retired = c.ids ++ s.data.store.retired ∧
      Drained s w [c.id] := by
  have before := List.perm_singleton.mp (measured aligned counts)
  obtain ⟨u,clear,cells,unchanged,kept,refs⟩ := discard aligned.good absent
  rw [before] at refs
  have one := List.perm_singleton.mp refs
  rw [← cells] at live
  obtain ⟨w,step,bal,none,rest,retired⟩ := last kept.kept.1 live (by simp [one])
  rw [unchanged] at retired
  have empty : w.refs = [] := by
    apply List.perm_nil.mp
    apply List.perm_iff_count.mpr
    intro id
    by_cases eq : id = c.id
    · subst id; exact none
    · rw [rest id eq,one]
      simp [Ne.symm eq]
  exact ⟨before,u,w,clear,unchanged,one,step,retired,
    (kept.frame [c.id]).trans bal,empty,emptyRefs empty⟩

#print axioms emptyRefs
#print axioms discard
#print axioms last
#print axioms drainNone
#print axioms drainOne
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Lifetime
