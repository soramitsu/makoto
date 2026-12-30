import HostTaskRoundWorker

/-! After scheduling a worker, its slot may hold the result rather than
    a live continuation. Both statuses preserve the issued identifier.
    Other workers and the parent keep their complete rows. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
open Schema Raw.Full Raw.Full.Goal
open HostReserve.VC.Package.Echo.Parent (root emptyObs grant)
open Cycle (Stamp)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {m : Mutex.Machine} {r t u : Mutex.Table}
    {i j tag : Nat} {q w : Mutex.Start} {s : Stamp}
    {a : HostBox.Request emptyObs} {ds : Schedule}

structure Inventory (r : Mutex.Table) (ds : Schedule) : Prop where
  cursor : r.tasks.next = 2 + grants ds
  rows : ∀ j, 2 ≤ j → (WorkerRow r j 14 ↔ j < 2 + grants ds)
  outside : ∀ j, 2 + grants ds ≤ j → r.tasks.read j = none
  zero : r.tasks.read 0 = none
  sync : synchronized r (ending ⟨0,0,0⟩ ds) = true

theorem Run.workers (h : Run p a ds r) : Inventory r ds := by
  obtain ⟨num,live,off,sync⟩ := h.inventory
  refine ⟨num,?_,off,?_,sync⟩
  · intro j low
    refine ⟨?_,fun hi => .inl ((live j low).mpr hi)⟩
    intro found
    by_cases late : j < 2 + grants ds
    · exact late
    simp [WorkerRow,off j (Nat.le_of_not_lt late)] at found
  · obtain ⟨_,_,_,_,_,_,setup,trace⟩ := h.entry
    have valid : r.tasks.Valid (fun _ _ => True) :=
      Tasks.Selection.Terminal.Search.bounded (Growth.append setup trace.endpoints.2.2.1)
    cases read : r.tasks.read 0 with
    | none => rfl
    | some v =>
      have positive := (valid.2 _ _ read).1.1
      omega

theorem WorkerMove.selected (h : WorkerMove m r t i) (inv : Inventory r ds) :
    2 ≤ i ∧ i < 2 + grants ds ∧
    (∃ q, r.tasks.read i = some (.live 14 q)) ∧ WorkerRow t i 14 := by
  obtain ⟨tag,q,live,_,_⟩ := h.active
  have low : 2 ≤ i := by
    have ne := h.other
    have pos : i ≠ 0 := by
      intro zero
      rw [zero,inv.zero] at live
      contradiction
    omega
  have hi : i < 2 + grants ds := by
    by_cases late : i < 2 + grants ds
    · exact late
    rw [inv.outside i (Nat.le_of_not_lt late)] at live
    contradiction
  refine ⟨low,hi,?_⟩
  rcases (inv.rows i low).mpr hi with ⟨w,here⟩ | ⟨x,done⟩
  · exact ⟨⟨w,here⟩,h.result here⟩
  · rw [live] at done
    cases done

theorem WorkerMove.preserves (h : WorkerMove m r t i) (inv : Inventory r ds) :
    Inventory t ds := by
  obtain ⟨low,hi,_,result⟩ := h.selected inv
  refine ⟨h.cursor.trans inv.cursor,?_,?_,(h.kept 0 (by omega)).trans inv.zero,h.sync inv.sync⟩
  · intro j lower
    by_cases same : j = i
    · subst j
      exact iff_of_true result hi
    simpa only [WorkerRow,h.kept j same] using inv.rows j lower
  · intro j late
    exact (h.kept j (by omega)).trans (inv.outside j late)

theorem Run.afterWorker (h : Run p a ds r) (move : WorkerMove (fullDriver p a) r t i) :
    Inventory t ds ∧ (∀ j, 2 ≤ j → j ≠ i →
      ((∃ q, t.tasks.read j = some (.live 14 q)) ↔ j < 2 + grants ds)) ∧
    ∃ z f c store, Opening p a z f c store ∧
      Reach p f a (tailDriver p a) (origin a f c store) (.jobs (.running t)) := by
  refine ⟨move.preserves h.workers,?_,?_⟩
  · intro j low ne
    rw [move.kept j ne]
    exact h.inventory.2.1 j low
  · obtain ⟨z,f,c,store,_,opening,setup,trace⟩ := h.entry
    exact ⟨z,f,c,store,opening,opening.runs
      ((Growth.append setup trace.endpoints.2.2.1).step move.step)⟩

#print axioms Run.workers
#print axioms WorkerMove.selected
#print axioms WorkerMove.preserves
#print axioms Run.afterWorker

end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Rounds
