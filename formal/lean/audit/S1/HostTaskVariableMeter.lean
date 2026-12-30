import HostTaskVariablePath
import HostFlowDynamicDuties

/-! An ordinary step spends at most one tick. Preserve
    every intermediate stop decision and the actual host log
    under any clock covering the last reached state. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
open Schema Raw.Full
open Mutex (Start generic)
open Mutex.Accept
open Constructor.Entry.Dispatch.Rules.Levels.Coverage (Clock.replayAt)
open HostReserve.VC.Package.Echo.Parent (emptyObs grant)
open Relay.Entry.Suffix (seen asked)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Discovery

variable {p : Schema.Program} {f : Func} {b u : Raw.Budget}
    {q v w : Start} {xs : List Nat} {i n : Nat} {x : Int} {flag : Bool}

theorem ticks (step : runPathAt b p f [i] q = some v) :
    q.ctrl.ticks ≤ v.ctrl.ticks ∧ v.ctrl.ticks ≤ q.ctrl.ticks+1 := by
  rw [runPathAt] at step
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at step
  obtain ⟨_,_,step⟩ := step
  split at step <;> try contradiction
  rename_i d did
  simp only [Option.bind_eq_some_iff,runPathAt,Option.some.injEq] at step
  obtain ⟨_,_,_,_,rfl⟩ := step
  exact ⟨Sequence.later d.advice,Dynamic.tick _ _ _ _ _⟩

theorem Path.cost (path : Path p b f xs q v) :
    q.ctrl.ticks ≤ v.ctrl.ticks ∧ v.ctrl.ticks ≤ q.ctrl.ticks+xs.length := by
  induction path with
  | last step _ => exact ticks step
  | more step _ _ ih =>
    have used := ticks step
    rw [List.length_cons]
    omega

theorem singlePaid (step : runPathAt b p f [i] q = some v)
    (depth : u.depth = b.depth) (paid : v.ctrl.ticks ≤ u.steps) :
    runPathAt u p f [i] q = some v :=
  (Clock.replayAt step depth (Nat.le_trans (ticks step).1 paid)).2.trans (if_pos paid)

theorem Path.paid (path : Path p b f xs q v) (depth : u.depth = b.depth)
    (time : v.ctrl.ticks ≤ u.steps) :
    Path p u f xs q v ∧ seen u p f xs q = seen b p f xs q := by
  induction path with
  | last step done =>
    have hit := singlePaid step depth time
    refine ⟨.last hit done,?_⟩
    rw [(head hit).2.2,(head step).2.2]
    rfl
  | more step go rest ih =>
    have hit := singlePaid step depth (Nat.le_trans rest.cost.1 time)
    obtain ⟨tail,same⟩ := ih time
    refine ⟨.more hit go tail,?_⟩
    rw [(head hit).2.2,(head step).2.2,same]

#print axioms ticks
#print axioms Path.cost
#print axioms singlePaid
#print axioms Path.paid
end Discovery
end Makoto.S1.HostLive.StaticFlow.CellStep.Listener.Configured
