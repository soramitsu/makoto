import HostGrantedRefusalInspect

/-! A checked refusal spends the same number of turns on every
    schedule. Its exit value is the actual unsigned byte two. -/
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

theorem exactTime (bits : Same o z) (finite : Tasks.Selection.Terminal.Search.Bounded u)
    (ok : inspect p b rest z n u s = true) (test : Raw.Full.Value → Prop) (k : Nat) :
    Tasks.Bound.finishes (machine p b o rest) test k u ↔ n ≤ k ∧ test (number 2 .U8) := by
  induction n generalizing k s u with
  | zero =>
    cases u with
    | fault | running => contradiction
    | exit v =>
      have eq : v = number 2 .U8 := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2
      rw [eq,Tasks.Bound.finishes]
      simp
  | succ n ih =>
    cases u with
    | fault => contradiction
    | exit => exact False.elim (Nat.succ_ne_zero n (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).1)
    | running r =>
      cases k with
      | zero => simp [Tasks.Bound.finishes]
      | succ k =>
        have progress := (Sweep.fired (exactAnswers _) finite (checked bits ok)).1
        simp only [inspect,Bool.and_eq_true,Option.any_eq_true,List.all_eq_true] at ok
        obtain ⟨⟨_,localOK⟩,xs,made,_,each⟩ := ok
        rw [← turnsAt (rest := rest) bits (List.all_eq_true.mpr localOK)] at made
        have next (v) (go : Tasks.Step (machine p b o rest) (.running r) v) :
            Tasks.Bound.finishes (machine p b o rest) test k v ↔
              n ≤ k ∧ test (number 2 .U8) := by
          obtain ⟨_,_,ran⟩ := each _ ((successors (exactAnswers _) finite made).mpr go)
          exact ih (Tasks.Selection.Terminal.Search.preserve finite go) ran k
        rw [Tasks.Bound.finishes,Nat.succ_le_succ_iff]
        constructor
        · obtain ⟨_,step⟩ := progress
          exact fun h => (next _ step).mp (h.2 _ step)
        exact fun h => ⟨progress,fun _ go => (next _ go).mpr h⟩

#print axioms exactTime
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Projected.Grant.Family.Refusal
