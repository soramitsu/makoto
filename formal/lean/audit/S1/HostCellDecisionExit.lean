import HostCellDecisionProgram

/-! After a nonpositive receive, only two local continuations remain.
    A parent may reach the budget boundary and a worker may return,
    in either order. Account for the completed entry still in the table. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
open Schema Raw.Full HostReserve.VC.Package.Echo.Parent
open Choices
open Worker.Joint.Single (cells)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def Waiting (m : Mutex.Machine) (a : Start) : Prop :=
  m.dispatch a = .fault .limit ∨ ∃ b, m.dispatch a = .next b ∧ m.dispatch b = .fault .limit

def Ending (m : Mutex.Machine) (r : Table) : Prop :=
  (∃ a, r.tasks.read 1 = some (.live 10 a) ∧ Waiting m a) ∧
  (r.tasks.read 2 = some (.done 14 Raw.Full.unit) ∨
    ∃ q, r.tasks.read 2 = some (.live 14 q) ∧ m.dispatch q = .ret Raw.Full.unit) ∧
  ∀ i, i ≠ 1 → i ≠ 2 → r.tasks.read i = none

def Tail (m : Mutex.Machine) : Choices.State → Prop
  | .running r => Ending m r
  | .fault f => f = .limit
  | _ => False

variable {p : Schema.Program} {o : Heap.Oracle} {s : Chain} {m : Mutex.Machine}
    {a u : Table} {z w child launch : Start} {b : Goal.EchoStart.Body} {g : Func}
    {accept deny : Post.Config} {out : Choices.State}

theorem Ending.move (ready : Ending m a) (step : Tasks.Step m (.running a) out) :
    Tail m out := by
  obtain ⟨⟨q,parent,wait⟩,right,rest⟩ := ready
  cases step with
  | @schedule _ i tag v _ read fire =>
    by_cases first : i = 1
    · subst i
      rw [parent] at read
      cases read
      rcases wait with stop | ⟨next,advance,limit⟩
      · rw [stop] at fire
        cases fire
        rfl
      · rw [advance] at fire
        cases fire
        refine ⟨⟨next,rfl,.inl limit⟩,right,fun j one two => ?_⟩
        simp [Tasks.Pool.resume,Tasks.Table.put,one,rest _ one two]
    by_cases second : i = 2
    · subst i
      rcases right with done | ⟨t,found,finish⟩
      · rw [done] at read
        cases read
      rw [found] at read
      cases read
      rw [finish] at fire
      cases fire
      · rename_i entry
        contradiction
      · refine ⟨⟨q,parent,wait⟩,.inl rfl,fun j one two => ?_⟩
        simp [Tasks.Table.put,two,rest _ one two]
    rw [rest i first second] at read
    contradiction

theorem Ending.later (ready : Ending m a)
    (reach : Tasks.Reachable m (.running a) out) : Tail m out := by
  induction reach with
  | refl => exact ready
  | step prior step ih =>
    cases step with
    | schedule live fire => exact Ending.move ih (.schedule live fire)

theorem Ending.progress (ready : Ending m a) :
    ∃ final, Tasks.Step m (.running a) final := by
  obtain ⟨⟨q,read,stop|⟨b,go,_⟩⟩,_⟩ := ready
  · exact ⟨_,.schedule read (stop.symm ▸ Tasks.Fire.fault)⟩
  · exact ⟨_,.schedule read (go.symm ▸ Tasks.Fire.next)⟩

#print axioms Ending.move
#print axioms Ending.later
#print axioms Ending.progress
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Decision
