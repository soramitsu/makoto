import HostPayloadDecision
import HostPayloadCost

/-! The two launch outcomes exhaust the reachable alternatives of
    the exchange. An inventory with no handles still checks that
    every exit has joined the worker and reclaimed the mutex. -/
namespace Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Transfer
open Inventory Tasks.Selection.Terminal.Search
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {xs ys : List Nat} {s : SharedHeap.State} {v : List Nat}

def noneHeld : View Frame (List Nat) := ⟨fun _ => [],fun _ => []⟩

theorem supported (a : Tasks.Pool Frame (List Nat)) :
    Tasks.Selection.Terminal.Search.Supports machine answers a := by
  intro i tag q _
  cases q with
  | swap j ys worker =>
    simp only [machine,alternatives]
    cases Tasks.Selection.readCell a j .mutex 2 <;> exact ⟨_,rfl⟩
  | _ => exact ⟨_,rfl⟩

theorem drained (xs ys : List Nat) :
    review machine answers noneHeld (fun _ => []) [] (fun _ => true) 7 (first xs ys) = true := by
  rfl

theorem quiet {a} (run : Tasks.Reachable machine (first xs ys) (.running a))
    (step : Tasks.Step machine (.running a) (.exit v)) : Inventory.Empty a :=
  (Inventory.released precise (drained xs ys) run step).1

theorem checked (ok : Good s) (same : s.refs = xs ++ ys) :
    review machine answers owners read s.refs (fun z => decide (z = xs ++ ys)) 7
      (first xs ys) = true := by
  apply Inventory.required precise (fun a _ => supported a)
  refine ⟨?_,fun a run => ⟨prefixes ok same run,fun _ step => quiet run step⟩⟩
  have yes := seven xs ys (fun z => decide (z = xs ++ ys) && decide (s.refs.Perm z)) (by simp [same])
  have done := (Tasks.Selection.Terminal.Search.correct precise yes).mp rfl
  simp only [Bool.and_eq_true,decide_eq_true_eq] at done
  simpa only [first,owners,decide_eq_true_eq] using done

#print axioms supported
#print axioms drained
#print axioms quiet
#print axioms checked
end Makoto.S1.Raw.Full.SharedHeap.Schedule.Payload.Transfer
