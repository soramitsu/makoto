import HostGrantedFamilyWalk

/-! Decompose the lifecycle invariant into a local obligation
    on the listener and a pair of wrappers for each worker. Only
    the scheduler's selected frame may require a local proof. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {i j h k extra : Nat} {side : Bool} {jobs : List Nat} {r t u : Mutex.Table}
    {q w : Mutex.Start} {m : Mutex.Machine} {o : Heap.Oracle}

variable {p : Schema.Program} {tag : Nat} {a : Mutex.Table} {v : Mutex.Start}

def Own (i : Nat) (v : Mutex.Start) :=
  policy.view.stack v = [101,102] ∧ (i = 1 → v.data.next = 2 ∧ v.aux 14 = none)

def Prepared (r : Mutex.Table) :=
  ∀ ⦃i tag q⦄, r.tasks.read i = some (.live tag q) → Own i q

def Returns (m : Mutex.Machine) (a : Mutex.Table) (i : Nat) :=
  ∀ ⦃r t : Mutex.Table⦄ ⦃q v : Mutex.Start⦄ ⦃tag : Nat⦄,
    Tasks.Reachable m (.running a) (.running r) → Frames r →
    r.tasks.read i = some (.live tag q) →
    Tasks.Fire m r i tag (m.dispatch q) (.running t) →
    t.tasks.read i = some (.live tag v) → Own i v

def Launched (m : Mutex.Machine) :=
  ∀ ⦃q tag c k⦄, m.dispatch q = .spawn tag c k → policy.view.stack c = [101,102]

theorem Frames.prepared (h : Frames r) : Prepared r := by
  intro i tag q hit
  have ok := List.all_eq_true.mp h.owners i (List.mem_range.mpr (h.rows.active hit).2.1)
  refine ⟨by simpa [hit] using ok,?_⟩
  intro eq
  have tagEq := (h.rows.active hit).2.2.1 eq
  subst i tag
  have seen := h.cursor
  have ready := h.clear
  simp [Denial.cursor,hit] at seen
  simp [waiting,hit] at ready
  exact ⟨seen,ready⟩

theorem frames (rows : Rounds.Roster r) (run : Prepared r) : Frames r := by
  obtain ⟨_,atParent⟩ := rows.parent
  obtain ⟨count,clean⟩ := (run atParent).2 rfl
  refine ⟨rows,by simp [Denial.cursor,atParent,count],by simp [waiting,atParent,clean],?_⟩
  apply List.all_eq_true.mpr
  intro i _
  cases seen : r.tasks.read i with
  | none => rfl
  | some slot =>
    cases slot with
    | done => rfl
    | live => exact beq_iff_eq.mpr (run seen).1

theorem Frames.accepted (h : Frames r) : scan r = true := by
  obtain ⟨size,zero,⟨_,atParent⟩,issued,_⟩ := h.rows
  simp only [scan,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨⟨size,zero⟩,by simp [atParent,leader]⟩,?_⟩,h.cursor⟩,h.clear⟩,h.owners⟩
  intro i hi
  by_cases early : i < 2
  · exact .inl early
  right
  rcases issued i (by omega) hi with ⟨_,hit⟩|⟨_,hit⟩ <;> simp [hit,person]

#print axioms Frames.prepared
#print axioms frames
#print axioms Frames.accepted
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family
