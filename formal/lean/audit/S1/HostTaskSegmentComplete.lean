import HostTaskSegmentInterval

/-! Every logged worker prefix follows a path in the finite list.
    The log before this interval supplies tracking for each next step. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f g : Func} {i j n : Nat}
    {bs : List UInt8} {b : Raw.Budget} {obs : Machine.Obs}


open Mutex (Start generic)
open Mutex.Accept
open Mutex.Accept.Continuous.Duration
open Constructor.Entry.Dispatch.Rules.Levels
open HostReserve.VC.Package.Echo.Parent (emptyObs root grant)
open Rounds (Log freshPool)
open Coverage.Transcript.Startup.Offset.Alone (Safe)
variable {q v : Start} {r t u : Mutex.Table} {xs ys : Events}
    {tag : Nat} {act : Mutex.Act}
    {m : Mutex.Machine} {o : Heap.Oracle}

open Mutex.Accept.Continuous.Signal (Origins select selected)
open Tasks.Selection (readCell_iff resultAt_iff)
open Rounds (lockAnswer)

theorem listedAll (origin : Origins p b m) (law : ListenerRules p b m)
    (one : Single u) (prior : Log m u xs r) (h : Between m r n t) :
    t ∈ tables p b m n r := by
  obtain ⟨ys,run,quiet,small⟩ := h
  induction run generalizing n with
  | start => cases n <;> simp [tables]
  | @record s t j g w es path live fire ih =>
    change Mutex.Accept.Continuous.Duration.count 1 (es ++ [(j,m.dispatch w)]) = 0 at quiet
    rw [Continuous.Duration.counted] at quiet
    by_cases yes : 1 = j
    · rw [if_pos yes] at quiet
      omega
    rw [if_neg yes,Nat.add_zero] at quiet
    simp only [List.length_append,List.length_singleton] at small
    cases n with
    | zero => omega
    | succ k =>
      exact Segments.append origin law one prior (ih (n:=k) quiet (by omega))
        ⟨j,g,w,Ne.symm yes,live,fire⟩

theorem exactList (origin : Origins p b m) (law : ListenerRules p b m)
    (one : Single u) (prior : Log m u xs r) :
    t ∈ tables p b m n r ↔ Between m r n t :=
  ⟨allListed origin,listedAll origin law one prior⟩


#print axioms listedAll
#print axioms exactList
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Segments
