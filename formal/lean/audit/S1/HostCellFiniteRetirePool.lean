import HostCellFiniteResults

/-! Keep the actual registry and both allocation cursors when scheduling
    the worker to completion before the parent polls. No schedule or
    well-typed registry is supplied by the caller. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Retire
open Schema Raw.Full Raw.Full.Goal HostReserve.VC.Package.Echo.Parent
open Again (mark Phase)
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

structure Resident (p : Schema.Program) (r : Table) : Prop where
  typed : Registry p r
  mutex : r.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩
  cells : r.cells.next = 3
  tasks : r.tasks.next = 3

variable {p : Schema.Program} {f : Func} {s : Chain} {z child g : Start} {r u : Table} {n : Nat}

theorem initial (setup : Setup p s) (z child : Start) :
    Resident p (Detach.granted s z child) := by
  refine ⟨?_,setup.resident.2.1,rfl,rfl⟩
  have first : Registry p (s.first.pool grant) := setup.pair.typed
  exact Tasks.Table.Valid.push first (x := ⟨.atomic,3,EchoCounter.word 0⟩) (by
    intro h; contradiction)

theorem advance (h : Waiting p f z g r n) (reg : Resident p r)
    (go : Choices.Chosen (full p f) r 2 (.running u)) : Resident p u := by
  have range : 0 ≤ mark n ∧ mark n ≤ 2 := by unfold mark; split <;> decide
  obtain ⟨a,eq,move⟩ := h.child.move rfl (by decide) h.count range.1 range.2 go
  cases eq
  refine ⟨?_,(move.cells 1 (by decide)).trans reg.mutex,move.cursor.trans reg.cells,
    move.size.trans reg.tasks⟩
  refine ⟨by rw [move.cursor]; exact reg.typed.1,?_⟩
  intro i c read
  rw [move.cursor]
  by_cases atCounter : i = 2
  · subst i
    have atTwo := move.effect
    unfold Again.Count at atTwo
    rw [atTwo] at read
    cases read
    exact ⟨by rw [reg.cells]; decide,by intro same; contradiction⟩
  · rw [move.cells i atCounter] at read
    exact reg.typed.2 _ _ read

theorem polledResident (reg : Resident p r) (h : Waiting p f z g r 3) :
    Resident p (polled p g r 3) := by
  refine ⟨?_,reg.mutex,reg.cells,reg.tasks⟩
  exact Tasks.Table.Valid.replace reg.typed h.count (y := ⟨.atomic,3,EchoCounter.word 1⟩)
    (by intro same; contradiction)

theorem completion (h : Waiting p f z g r 3) :
    (polled p g r 3).tasks.read 2 = some (.done 14 Raw.Full.unit) := by
  have lane : Phase (full p f) (r.tasks.read 2) 3 := h.child
  change r.tasks.read 2 = _
  generalize r.tasks.read 2 = slot at lane ⊢
  cases lane
  rfl

theorem beforePoll {r : Table} {n : Nat} (start : Tasks.Reachable (full p f) (.running s.firstPool) (.running r))
    (reg : Resident p r) (h : Waiting p f z g r n) (le : n ≤ 3) :
    ∃ t, Tasks.Reachable (full p f) (.running s.firstPool) (.running t) ∧
      Waiting p f z g t 3 ∧ Resident p t := by
  by_cases last : n = 3
  · subst n; exact ⟨_,start,h,reg⟩
  obtain ⟨u,step,w⟩ := h.next (by omega)
  have next := advance h reg step
  obtain ⟨_,_,found,fire⟩ := step
  exact beforePoll (r := u) (n := n+1) (.step start (.schedule found fire)) next w (by omega)
termination_by 3-n
decreasing_by omega

#print axioms advance
#print axioms polledResident
#print axioms beforePoll
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite.Retire
