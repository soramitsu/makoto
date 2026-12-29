import HostCellRunSchedules

/-! Keep the first worker runnable while the parent converts its
    reply and issues the second request. The counter need not be zero
    when the second request fires. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
open Raw.Full Choices
set_option autoImplicit false
set_option maxHeartbeats 5600000

def Parent (m : Mutex.Machine) (last worker : Start) (r : Table) (waiting : Bool) :=
  ∃ q, r.tasks.read 1 = some (.live 10 q) ∧
    if waiting then ∃ v, m.dispatch q = .next v ∧ m.dispatch v = .spawn 14 worker (back last)
    else m.dispatch q = .spawn 14 worker (back last)

structure Between (p : Schema.Program) (o : Heap.Oracle) (last worker : Start)
    (r : Table) (waiting : Bool) (j : Nat) : Prop where
  ready : Job p o worker
  returnAt : ∀ i, (host p o).dispatch (back last i) = .fault .limit
  frame : last.aux = fixed ∧ Separate last ∧ hole last 35 = true
  parent : Parent (host p o) last worker r waiting
  left : Lane (host p o) true (r.tasks.read 2) j
  count : Count r (mark j)
  rest : ∀ i, i ≠ 1 → i ≠ 2 → r.tasks.read i = none
  size : r.tasks.next = 3

variable {p : Schema.Program} {o : Heap.Oracle} {last worker : Start}
    {r : Table} {j i : Nat} {waiting : Bool} {out : Choices.State}

theorem Between.forks (h : Between p o last worker r false j) (yes : Bool) :
    let u := resultPool r last worker yes
    Chosen (host p o) r 1 (.running u) ∧ Answer r last worker yes ∧
    PairRun (host p o) u u yes j 0 := by
  intro u
  obtain ⟨q,read,ready⟩ := h.parent
  have booked := answers h.frame.1 h.frame.2.1 h.frame.2.2 h.size
    (h.rest 3 (by decide) (by decide)) worker yes
  refine ⟨(branch (last := last) (worker := worker) read ready _).mpr ⟨yes,rfl⟩,booked,?_⟩
  obtain ⟨parent,left,right,_,same,_⟩ := booked
  refine ⟨rfl,⟨_,parent,h.returnAt _⟩,?_,?_,?_,?_,rfl,fun _ _ => rfl,rfl⟩
  · change Lane _ _ ((resultPool r last worker yes).tasks.read 2) _
    rw [left]; exact h.left
  · change Lane _ _ ((resultPool r last worker yes).tasks.read 3) _
    rw [right]
    cases yes
    · exact ⟨rfl,rfl⟩
    · exact h.ready.starts
  · unfold Count u
    rw [same,show mark 0 = 0 by rfl,Int.add_zero]
    exact h.count
  · intro i one two three
    cases yes <;> simp [u,resultPool,Tasks.Rights.fork,Tasks.Pool.resume,Tasks.Table.put,
      Tasks.Table.push,one,three,h.size,h.rest _ one two]

theorem Between.workerStep (h : Between p o last worker r waiting j)
    (go : Chosen (host p o) r 2 out) :
    ∃ u, out = .running u ∧ Between p o last worker u waiting (j+1) := by
  have range : 0 ≤ mark j ∧ mark j ≤ 2 := by unfold mark; split <;> decide
  obtain ⟨u,eq,after⟩ := h.left.move rfl (by decide) h.count range.1 range.2 go
  obtain ⟨q,read,ready⟩ := h.parent
  refine ⟨u,eq,h.ready,h.returnAt,h.frame,⟨q,(after.other 1 (by decide)).trans read,ready⟩,
    after.next,?_,fun i one two => (after.other i two).trans (h.rest _ one two),after.size.trans h.size⟩
  rw [show mark (j+1) = mark j + mark (j+1) - mark j by omega]
  exact after.effect

theorem Between.conversion (h : Between p o last worker r true j) :
    ∃ u, (∀ out, Chosen (host p o) r 1 out ↔ out = .running u) ∧
      Between p o last worker u false j := by
  obtain ⟨q,read,ready⟩ := h.parent
  simp only [if_true] at ready
  obtain ⟨v,move,action⟩ := ready
  refine ⟨r.resume 1 10 v,?_,h.ready,h.returnAt,h.frame,⟨v,rfl,action⟩,h.left,h.count,?_,h.size⟩
  · intro out
    constructor
    · rintro ⟨_,_,found,fire⟩
      rw [read] at found
      cases found
      rw [move] at fire
      cases fire; rfl
    · rintro rfl
      exact ⟨_,_,read,by rw [move]; exact .next⟩
  · intro i one two
    simp [Tasks.Pool.resume,Tasks.Table.put,one,h.rest i one two]

#print axioms Between.forks
#print axioms Between.workerStep
#print axioms Between.conversion
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Again
