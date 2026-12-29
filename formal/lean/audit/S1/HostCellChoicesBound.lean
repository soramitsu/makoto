import HostCellChoicesSafety

/-! Bound every continuing sequence by its first service action. Retain
    the chosen task identifier so that a move with the same target pool
    cannot stand in for an actual worker selection. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Choices
open Raw.Full
set_option autoImplicit false
set_option maxHeartbeats 3600000

variable {m : Mutex.Machine} {r a b : Table} {z child w : Start}
  {deny accept : Post.Config} {i n : Nat} {service : Service}

/-- A continuing step either decreases the stage rank or selects the
    live service worker. A parent limit never has a continuing target. -/
theorem continuing (h : Exhaustive m r z child w deny accept service)
    (atPool : Stage r z child w deny accept a n) (run : Chosen m a i (.running b)) :
    (∃ k, Stage r z child w deny accept b k ∧ k < n) ∨
    (i = 2 ∧ a.tasks.read 2 = some (.live 14 w) ∧
      Tasks.Fire m a 2 14 (service w) (.running b)) := by
  have move : Tasks.Step m (.running a) (.running b) := by
    obtain ⟨_,_,live,fire⟩ := run
    exact .schedule live fire
  cases atPool with
  | fork =>
    rcases (forkStep h.start).mp move with e|e <;> cases e
    · exact .inl ⟨_,.refused,by decide⟩
    · exact .inl ⟨_,.granted,by decide⟩
  | refused =>
    cases (onlyStep h.refused).mp move
    exact .inl ⟨_,.closed,by decide⟩
  | closed =>
    rcases (paused h.closed).mp move with e|⟨_,e,_⟩ <;> contradiction
  | granted =>
    rcases (firstSteps h.granted).mp move with e|e <;> cases e
    · exact .inl ⟨_,.parentFirst,by decide⟩
    · exact .inl ⟨_,.childFirst,by decide⟩
  | parentFirst =>
    rcases (remaining h.parentFirst).mp move with e|e
    · contradiction
    · cases e
      exact .inl ⟨_,.together,by decide⟩
  | childFirst =>
    rcases (h.childFirst.choices _ _).mp run with ⟨_,fire⟩|⟨id,_,eq,fire⟩
    · cases fire
      rw [← Post.resumeCommutes]
      exact .inl ⟨_,.together,by decide⟩
    · cases eq
      exact .inr ⟨id,rfl,fire⟩
  | together =>
    rcases (h.together.choices _ _).mp run with ⟨_,fire⟩|⟨id,_,eq,fire⟩
    · cases fire
    · cases eq
      exact .inr ⟨id,rfl,fire⟩

/-- No fairness premise. In a run lasting longer than the current
    rank there is an actual selection of the worker at service entry.
    Before that selection the registry still has its pre-fork value. -/
theorem serviceIn (h : Exhaustive m r z child w deny accept service)
    (path : Nat → Table) (ids : Nat → Nat)
    (start : Stage r z child w deny accept (path 0) n)
    (runs : ∀ j, j ≤ n → Chosen m (path j) (ids j) (.running (path (j+1)))) :
    ∃ j, j ≤ n ∧ ids j = 2 ∧ (path j).cells = r.cells ∧
      (path j).tasks.read 2 = some (.live 14 w) ∧
      Tasks.Fire m (path j) 2 14 (service w) (.running (path (j+1))) := by
  induction n using Nat.strongRecOn generalizing path ids with
  | ind n ih =>
    rcases continuing h start (runs 0 (Nat.zero_le _)) with ⟨k,next,lt⟩|⟨id,live,fire⟩
    · obtain ⟨j,le,id,cells,live,fire⟩ := ih k lt (fun i => path (i+1))
        (fun i => ids (i+1)) next (fun i hi => runs (i+1) (by omega))
      exact ⟨j+1,by omega,id,cells,live,fire⟩
    · exact ⟨0,Nat.zero_le _,id,(reachable h start).2,live,fire⟩

/-- Four permitted continuing decisions starting at the inspected fork
    necessarily include task 2 running the supplied service. -/
theorem selectedIn (h : Exhaustive m r z child w deny accept service)
    (path : Nat → Table) (ids : Nat → Nat) (ds : Nat → Decision)
    (start : path 0 = r)
    (runs : ∀ j, j ≤ 3 → Tasks.Selection.Permitted m (path j) (ids j) (ds j) ∧
      Tasks.Selection.select m (path j) (ids j) (ds j) = some (path (j+1))) :
    ∃ j, j ≤ 3 ∧ ids j = 2 ∧ (path j).cells = r.cells ∧
      (path j).tasks.read 2 = some (.live 14 w) ∧
      Tasks.Fire m (path j) 2 14 (service w) (.running (path (j+1))) := by
  apply serviceIn h path ids
  · rw [start]
    exact .fork
  · intro j bound
    exact Tasks.Selection.selected_iff.mp ⟨_,runs j bound⟩

/-- Use the word in the live cell at the instant the worker fires.
    The old word is returned to the caller and the registry receives
    exactly the increment reduced modulo 2^64. -/
theorem increment {p : Schema.Program} {o : Heap.Oracle}
    {k : EchoCounter.K Start} {x : Int} {out : State}
    (found : r.cells.read 2 = some ⟨.atomic,3,EchoCounter.word x⟩) :
    Tasks.Fire (machine p o service) r 2 14 (.atomic 2 3 (EchoCounter.op .service k)) out ↔
      out = .running ((r.resume 2 14 (k 35 (EchoCounter.word x))).replaceCell 2
        (some ⟨.atomic,3,EchoCounter.word ((x+1) % (2:Int)^64)⟩)) := by
  rw [EchoCounter.transition rfl found]
  simp [EchoCounter.after,EchoCounter.update,EchoCounter.increments,EchoCounter.dst,Raw.Full.wrap]

#print axioms continuing
#print axioms serviceIn
#print axioms selectedIn
#print axioms increment
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Choices
