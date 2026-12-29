import EchoProgramTable

/-! Combine the ordinary, host and pair generators by their actual
    priority. The model premise is shared by the whole table. -/
namespace Makoto.S1.HostLive.StaticFlow.EchoProgram
open Schema Raw Full Goal
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

variable [base : Meaning] {p : Schema.Program} {i : Nat}

def Valid (p : Schema.Program) (i : Nat) :=
  ∀ f rs, p.fns[i]? = some f → f.body.isSome = true → picked p f = some rs →
    Wrapper.AllGoals p rs

def Settled (p : Schema.Program) :=
  ∀ i f, p.fns[i]? = some f → f.body.isSome = true →
    ∃ rs, picked p f = some rs ∧ (i,rs.length) ∈ counts ∧ Wrapper.AllGoals p rs

theorem host {g : Func} {rows : List Obligation}
    (fn : p.fns[i]? = some g) (generated : HostQuestions.goals p g = some rows)
    (valid : Wrapper.AllGoals p rows) : Valid p i := by
  intro f rs slot _ made
  rw [fn] at slot
  cases slot
  simp only [picked,generated,Option.some.injEq] at made
  exact made ▸ valid

theorem stats {tags : EchoStats.Labels} (proof : EchoStats.Checked p i tags) : Valid p i := by
  obtain ⟨g,gs,fn,absent,generated,_,ok⟩ := proof
  intro f rs slot _ made
  rw [fn] at slot
  cases slot
  simp only [picked,absent,generated,Option.map_some,Option.some.injEq] at made
  subst rs
  intro q mem
  obtain ⟨r,inside,rfl⟩ := List.mem_map.mp mem
  exact ok r inside

theorem port {n : Nat} (proof : ∃ f code rows, PortRows.Caller p i n f code rows) :
    Valid p i := by
  obtain ⟨_,_,_,ok⟩ := proof
  apply host ok.fn ok.ordered
  exact fun g mem => ok.valid g ((List.mergeSort_perm _ _).mem_iff.mp mem)

omit base in
theorem plain (inventory : Table p) (evidence : Evidence p) {m : Meaning}
    (follows : Follows p m) (inside : i ∈ EchoSelection.slots) : @Valid m p i := by
  intro f rs slot body made
  obtain ⟨rows,generated⟩ := Option.isSome_iff_exists.mp (inventory.ordinary i inside f slot)
  simp only [picked,HostQuestions.goals,generated,Option.some.injEq] at made
  subst rs
  exact @evidence.typed m follows i (List.contains_iff_mem.mpr inside) f rows slot body generated

omit base in
theorem settle [m : Meaning] (inventory : Table p) (evidence : Evidence p)
    (follows : Follows p m) (worker : Valid p 7) (main : Valid p 10) : Settled p := by
  intro j f slot body
  obtain ⟨rows,made,entry,_⟩ := inventory.each j f slot body
  refine ⟨rows,made,entry,?_⟩
  suffices valid : Valid p j from valid f rows slot body made
  have index : j ∈ counts.map Prod.fst := List.mem_map.mpr ⟨_,entry,rfl⟩
  simp only [counts,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at index
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨_,_,_,send,ordered,_⟩ := evidence.send
    exact host send.fn send.ordered ordered
  · exact plain inventory evidence follows (by simp [EchoSelection.slots])
  · exact worker
  · exact port evidence.ports.listen
  · exact port evidence.ports.limit
  · exact main
  · exact plain inventory evidence follows (by simp [EchoSelection.slots])
  · exact plain inventory evidence follows (by simp [EchoSelection.slots])
  · exact stats evidence.stats.forward
  · obtain ⟨_,fn,_,empty⟩ := evidence.stats.worker
    exact host fn empty (by intro g mem; contradiction)
  · exact stats evidence.stats.constructorRows
  · exact stats evidence.stats.update
  · exact plain inventory evidence follows (by simp [EchoSelection.slots])
  · exact stats evidence.stats.test
  · exact plain inventory evidence follows (by simp [EchoSelection.slots])
  · exact plain inventory evidence follows (by simp [EchoSelection.slots])

#print axioms settle
end Makoto.S1.HostLive.StaticFlow.EchoProgram
