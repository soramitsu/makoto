import HostCellFiniteNotify
import HostCellFiniteDetachBytes

/-! The parent may poll at any of the worker's four positions. The
    counter value at the load depends on completion of the atomic
    operation, independent of whether the worker has returned. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
open Schema Raw.Full Raw.Full.Goal SharedCells HostReserve.VC.Package.Echo.Parent
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open Again (Count mark Lane Phase PairRun Plays)
open Choices (Chosen)

structure Waiting (p : Schema.Program) (f : Func) (z g : Start) (r : Table) (n : Nat) : Prop where
  dispatch : (full p f).dispatch (back z Detach.childId) =
    .atomic 2 3 (EchoCounter.op .poll (Detach.save p g))
  cut : ∀ x : Int, x = 0 ∨ x = 1 → (full p f).dispatch (Detach.resume p g x) = .fault .limit
  parent : r.tasks.read 1 = some (.live 10 (back z Detach.childId))
  child : Lane (full p f) true (r.tasks.read 2) n
  count : Count r (mark n)
  rest : ∀ i, i ≠ 1 → i ≠ 2 → r.tasks.read i = none

variable {p : Schema.Program} {f : Func} {z child g : Start} {s : Chain}
    {r u : Table} {n i : Nat} {out : Choices.State}

theorem waiting (cert : Detach.Checked p f s z child g)
    (ready : Phase (full p f) (some (.live 14 child)) 0) :
    let v := Detach.granted s z child
    Tasks.Reachable (full p f) (.running s.firstPool) (.running v) ∧
    Waiting p f z g v 0 := by
  intro v
  obtain ⟨begin,act,_⟩ := cert.schedule (work p)
  refine ⟨begin,act,?_,rfl,ready,rfl,?_⟩
  · intro x bound
    obtain ⟨_,_,_,_,pending,_⟩ := cert.steps
    obtain ⟨_,_,cut⟩ := cert.both x bound
    exact Detach.limited pending cut
  · have alone : Choices.Solo (s.finished grant) (s.success grant) := by
      refine ⟨rfl,fun j ne => ?_⟩
      simp [Chain.finished,Chain.post,Chain.resumed,Ticket.pool,issued,fresh,counterPool,
        CellStep.created,initial,Tasks.Pool.resume,Tasks.Table.put,Tasks.Table.push,Tasks.Table.empty,ne]
    exact (alone.fork rfl z child).vacant

def polled (p : Schema.Program) (g : Start) (r : Table) (n : Nat) :=
  Detach.result r p g (mark n)

theorem Waiting.poll (h : Waiting p f z g r n) :
    let v := polled p g r n
    (∀ out, Chosen (full p f) r 1 out ↔ out = .running v) ∧
    v.tasks.read 1 = some (.live 10 (Detach.resume p g (mark n))) ∧
    PairRun (full p f) v v false n 0 := by
  intro v
  obtain ⟨_,parent,same,count,_,exactStep⟩ := Detach.pollStep h.dispatch h.parent h.count
  have bit : mark n = 0 ∨ mark n = 1 := by unfold mark; split <;> simp
  have rest (j : Nat) (one : j ≠ 1) (two : j ≠ 2) : v.tasks.read j = none := by
    simp [v,polled,Detach.result,EchoCounter.after,Tasks.Pool.replaceCell,
      Tasks.Pool.resume,Tasks.Table.put,one,h.rest j one two]
  refine ⟨exactStep,parent,rfl,⟨_,parent,h.cut _ bit⟩,?_,?_,?_,
    fun j one two _ => rest j one two,rfl,fun _ _ => rfl,rfl⟩
  · change v.tasks.read 2 = r.tasks.read 2 at same
    rw [same]
    exact h.child
  · exact ⟨rest 3 (by decide) (by decide),rfl⟩
  · rw [show mark n + mark 0 = mark n by simp [mark]]
    exact count

theorem Waiting.worker (h : Waiting p f z g r n)
    (go : Chosen (full p f) r 2 out) :
    ∃ u, out = .running u ∧ Waiting p f z g u (n+1) := by
  have range : 0 ≤ mark n ∧ mark n ≤ 2 := by unfold mark; split <;> decide
  obtain ⟨a,next,move⟩ := h.child.move rfl (by decide) h.count range.1 range.2 go
  refine ⟨a,next,h.dispatch,h.cut,(move.other 1 (by decide)).trans h.parent,move.next,?_,
    fun i one two => (move.other _ two).trans (h.rest i one two)⟩
  rw [show mark (n+1) = mark n + mark (n+1) - mark n by omega]
  exact move.effect

theorem Waiting.next (h : Waiting p f z g r n) (room : n < 3) :
    ∃ u, Chosen (full p f) r 2 (.running u) ∧ Waiting p f z g u (n+1) := by
  obtain ⟨u,go⟩ := h.child.available (by decide) rfl h.count room
  obtain ⟨_,eq,done⟩ := h.worker go
  cases eq
  exact ⟨_,go,done⟩

#print axioms waiting
#print axioms Waiting.poll
#print axioms Waiting.worker
#print axioms Waiting.next
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Finite
