import HostGrantedRefusalRelease

/-! A refusal leaves no issued worker IDs at any running cut.
    The same workspace formula therefore covers all startup branches. -/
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

theorem residual (bits : Same o z)
    (ran : inspect p b rest z n (Tasks.initial 10 q) s = true)
    (path : Tasks.Reachable (machine p b o rest) (Tasks.initial 10 q) v) :
    ∃ k t, inspect p b rest z k v t = true := by
  induction path with
  | refl => exact ⟨_,_,ran⟩
  | step prior go ih =>
    obtain ⟨k,t,h⟩ := ih
    cases go with
    | schedule active fire =>
      cases k with
      | zero => contradiction
      | succ k =>
        simp only [inspect,Bool.and_eq_true,Option.any_eq_true,List.all_eq_true] at h
        obtain ⟨⟨_,localOK⟩,xs,made,_,each⟩ := h
        rw [← turnsAt (rest := rest) bits (List.all_eq_true.mpr localOK)] at made
        have member := (successors (exactAnswers _) (bounded prior) made).mpr (.schedule active fire)
        obtain ⟨_,_,next⟩ := each _ member
        exact ⟨_,_,next⟩

theorem beforeFork (pass : all p rest q = true) (no : ¬ Both o)
    (path : Tasks.Reachable (machine p root.budget o rest) (Tasks.initial 10 q) (.running r)) :
    r.tasks.next = 2 ∧ BalanceAt (machine p root.budget o rest) o q r := by
  obtain ⟨k,t,checked⟩ := residual (pinned o) (observed pass no) path
  cases k with
  | zero => contradiction
  | succ k =>
    simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at checked
    have size := checked.1.1
    refine ⟨size,?_⟩
    unfold BalanceAt
    rw [size]
    exact balanced pass no path

#print axioms residual
#print axioms beforeFork
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family.Refusal
