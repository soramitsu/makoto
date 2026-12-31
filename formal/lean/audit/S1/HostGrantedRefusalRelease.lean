import HostGrantedRefusalInspect

/-! Enumerate the three possible denied answer pairs. Each check
    covers all choices and tails, including every cleanup order. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family.Refusal
open Schema Raw.Full Raw.Full.Goal Raw.Full.SharedHeap.Schedule.Lifetime
open Tasks.Selection.Terminal.Search
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Raw.Full.SharedHeap.Schedule
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 8192

variable {p : Schema.Program} {b : Raw.Budget} {rest : Mutex.Machine}
    {u v : Tasks.State Mutex.Start Raw.Full.Value Raw.Full.Fault}
    {a r : Denial.Pool} {q : Mutex.Start} {n : Nat} {ids : List Nat}
    {s t : SharedHeap.State} {o z : Heap.Oracle} {cs : List Sweep.Change}

def twoBits (first second : Bool) : Heap.Oracle :=
  fun i => if i = 0 then first else second

theorem pinned (o : Heap.Oracle) : Same o (twoBits (o 0) (o 1)) := by
  intro i short
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl

def budget (o : Heap.Oracle) : Nat := if o 0 then 6 else 3

def replay (p : Schema.Program) (rest : Mutex.Machine) (q : Mutex.Start) (z : Heap.Oracle) :=
  inspect p root.budget rest z (budget z) (Tasks.initial 10 q) (fresh 0)

def all (p : Schema.Program) (rest : Mutex.Machine) (q : Mutex.Start) :=
  replay p rest q (twoBits false false) && replay p rest q (twoBits false true) &&
    replay p rest q (twoBits true false)

theorem observed (pass : all p rest q = true) (no : ¬ Both o) :
    replay p rest q (twoBits (o 0) (o 1)) = true := by
    simp only [all,Bool.and_eq_true] at pass
    cases left : o 0 <;> cases right : o 1
    · exact pass.1.1
    · exact pass.1.2
    · exact pass.2
    exact (no ⟨left,right⟩).elim

theorem anyRefusal (pass : all p rest q = true) (no : ¬ Both o) :
    Sweep.Safe (machine p root.budget o rest) policy o Denial.status (budget o) 10 q (fresh 0) :=
  Sweep.sound (exactAnswers _) (valid 0) (checked (pinned o) (observed pass no))

theorem balanced (pass : all p rest q = true) (no : ¬ Both o)
    (path : Tasks.Reachable (machine p root.budget o rest) (Tasks.initial 10 q) (.running r)) :
    ∃ s, Sweep.Track (machine p root.budget o rest) policy o 10 q (fresh 0) (.running r) s ∧
      SharedHeap.Kept (fresh 0) s ∧ Payload.Holds policy.view policy.read s r ∧
      ∀ order, order.Perm s.roots → ∃ u, Sweep.run s order = some u ∧
        Sweep.Closed s u ∧ SharedHeap.Balance s u
          (Payload.Inventory.inspect policy.view policy.read r) [] := by
  have safe := anyRefusal pass no
  obtain ⟨s,trace⟩ := (safe.coverage _).mp path
  have holds := safe.live _ _ trace
  exact ⟨_,trace,safe.conserved _ _ trace,holds,fun _ order => Sweep.drain holds order⟩

#print axioms pinned
#print axioms observed
#print axioms anyRefusal
#print axioms balanced
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family.Refusal
