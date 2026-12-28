import HostMutexSequence
import HostCellProjection
import HostCellLifetime

/-! At either denial, inspect the actual last scheduled pool before the
    entry returns. The handles in that pool address resident cells. The
    name function denotes separate external wrapper identities. The two
    setup switch arms clear every local on the address-free side. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Lifetime
open Raw.Full SharedCells
open Worker.Joint.Single (cells)
open HostReserve.VC.Package.Echo.Parent
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {p : Schema.Program} {s : Chain} {o : Heap.Oracle}

def refs (name : Nat → Nat) : Option S1.Value → List Nat
  | some (.shared (.mutex i)) | some (.shared (.atomic i))
  | some (.optional (some (.shared (.mutex i)))) | some (.optional (some (.shared (.atomic i)))) =>
    [name i]
  | _ => []

/-- Scan the whole auxiliary frame at the setup and dispatch boundaries.
    At these points every resident reference is a wrapper. Raw constructor
    handles have already been consumed. -/
def owners (name : Nat → Nat) : SharedHeap.Schedule.View Start Raw.Full.Value where
  stack q := (List.range 48).flatMap fun j => refs name (q.aux j)
  result _ := []

def rejected := setSlot prior 9 (some (.optional none))
def rollback := setSlot (setSlot prior 12 (some (wrapped cells.mu))) 14 (some (.optional none))

theorem firstSlots (h : Ready p s) (no : o 0 = false) :
    (s.first.sent o).aux = rejected ∧ (s.declined o).aux = prior := by
  refine ⟨?_,(h.first.rejection o).2⟩
  have cursor : s.first.change.after.data.next = 0 := by
    rw [(made h.first.first).frame]
    exact (actual h.first.read).cursor
  funext i
  by_cases eq : i = 9
  · subst i
    change some (S1.Value.optional (if o s.first.change.after.data.next then _ else none)) = _
    rw [cursor,no]
    rfl
  by_cases raw : i = 8 <;>
    simp [Ticket.sent,output,published,created,h.first.initialFrame,rejected,setSlot,prior,eq,raw]

theorem secondSlots (h : Ready p s) (pass : o 0 = true) (no : o 1 = false) :
    (s.sent o).aux = rollback ∧ (s.failed o).aux = prior := by
  refine ⟨?_,(h.first.rolledBack o s.ctrl s.next s.no).2⟩
  obtain ⟨_,_,value,_⟩ := h.atomic pass
  rw [no] at value
  funext i
  by_cases eq : i = 14
  · subst i; exact value
  have saved : (s.mid o).aux = setSlot prior 12 (some (wrapped cells.mu)) :=
    (h.first.acceptance o).2
  by_cases raw : i = 13
  · subst i; rfl
  · simp only [Chain.sent,counterResult,published,register,setSlot,if_neg eq,if_neg raw,saved,rollback]

theorem lastSlots (h : Ready p s) (stop : (o 0 && o 1) = false) :
    (s.lastNode o).aux = prior ∧ ∀ name, (owners name).stack (s.lastNode o) = [] := by
  have empty : (s.lastNode o).aux = prior := by
    cases first : o 0 with
    | false => simpa [Chain.lastNode,first] using (firstSlots h first).2
    | true =>
      simp only [first,Bool.true_and] at stop
      simpa [Chain.lastNode,first,stop] using (secondSlots h first stop).2
  exact ⟨empty,fun _ => by simp only [owners,empty]; rfl⟩

private theorem onlyParent {r : Table} {q : Start}
    (size : r.tasks.next = 2) (zero : r.tasks.read 0 = none)
    (parent : r.tasks.read 1 = some (.live 10 q)) (name : Nat → Nat) (id : Nat) :
    (owners name).count r.tasks id = ((owners name).stack q).count id := by
  unfold SharedHeap.Schedule.View.count
  rw [size]
  change 0 + ((owners name).ids (r.tasks.read 0)).count id +
    ((owners name).ids (r.tasks.read 1)).count id = _
  rw [zero,parent]
  exact Nat.zero_add _

theorem firstCounts (h : Ready p s) (no : o 0 = false) (name : Nat → Nat) (id : Nat) :
    (owners name).count (s.first.pool o).tasks id = 0 := by
  rw [onlyParent (r := s.first.pool o) (q := s.first.sent o) rfl rfl rfl]
  simp only [owners,(firstSlots h no).1]
  rfl

theorem secondCounts (h : Ready p s) (pass : o 0 = true) (no : o 1 = false)
    (name : Nat → Nat) (id : Nat) :
    (owners name).count (s.post o).tasks id = [name 1].count id := by
  rw [onlyParent (r := s.post o) (q := s.sent o) rfl rfl rfl]
  simp only [owners,(secondSlots h pass no).1]
  rfl

/-- The return consumes the current task state. There is no continuing
    task pool after exit and hence no implied cell deletion. -/
structure Exit (p : Schema.Program) (o : Heap.Oracle) (s : Chain) (r : Table)
    (q dest : Start) (k : Tasks.Kind) : Prop where
  aux : dest.aux = prior
  returned : unwrap p root.budget q k = some (dest,some (number 2 .U8))
  reachable : ∀ rest, Tasks.Reachable (combined p o rest) (.running s.firstPool) (.running r)
  exit : ∀ rest, Tasks.Step (combined p o rest) (.running r) (.exit (number 2 .U8))
  resident : r.cells.read 1 = some ⟨.mutex,2,EchoLock.stats 0 0⟩

theorem firstExit (h : Ready p s) (no : o 0 = false) :
    Exit p o s (s.first.pool o) (s.first.sent o) (s.declined o) .mutex ∧
    (s.first.pool o).cells.next = 2 ∧ (s.first.pool o).cells.read 2 = none := by
  obtain ⟨_,held,active,_⟩ := h.first.options o
  refine ⟨⟨(firstSlots h no).2,(h.early no).1,fun rest => (h.beforeChoice o rest).1,?_,held⟩,
    rfl,rfl⟩
  intro rest
  apply Tasks.Step.schedule active
  rw [(h.beforeChoice o rest).2,choose,(h.early no).1]
  exact .exit rfl

theorem secondExit (h : Ready p s) (pass : o 0 = true) (no : o 1 = false) :
    Exit p o s (s.post o) (s.sent o) (s.failed o) .atomic ∧
    (s.post o).cells.next = 3 ∧
    (s.post o).cells.read 2 = some ⟨.atomic,3,EchoCounter.word 0⟩ := by
  obtain ⟨_,held,atomic,_⟩ := contents s o h
  refine ⟨⟨(secondSlots h pass no).2,(h.fail pass no).1,
    fun rest => (h.afterChoice pass rest).1,?_,held⟩,rfl,atomic⟩
  intro rest
  have active : (s.post o).tasks.read 1 = some (.live 10 (s.sent o)) := rfl
  apply Tasks.Step.schedule active
  rw [(h.afterChoice pass rest).2,choose,(h.fail pass no).1]
  exact .exit rfl

#print axioms lastSlots
#print axioms firstCounts
#print axioms secondCounts
#print axioms firstExit
#print axioms secondExit
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Lifetime
