import HostMixedShutdownJointRules
import HostMixedShutdownJointReplay
import HostWorkerSignalGap

/-! Changing the listener clock between turns preserves the worker
    accounts. Charge a notification to its worker and charge a park
    or wake to the listener, even when the scheduler requested a select. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open HostReserve.VC.Package.Echo.Parent (emptyObs)
open Listener.Configured (time)
open Mutex.Accept.Continuous
variable {p : Schema.Program} {level minimum slice : Nat} {worker caller : Raw.Budget}
    {o : Heap.Oracle} {v : Mutex.Start} {m : Mutex.Machine}
    {service : HostBox.Request emptyObs}

open Duration (ListenerRules)
variable {s j u : Signal.Joint} {n n₀ : Nat} {xs : List Nat} {ks ls : List Turn}

def slot (k : Turn) := Signal.slot k.2

theorem routeSlot (j : Signal.Joint) (now : Nat) (k : Signal.Choice) :
    Signal.slot (route j now k) = slot (now,k) := by
  cases k with
  | select i grant =>
    by_cases eq : i = 1
    · subst i
      simp only [route,slot]
      repeat' first | rfl | split
    simp [route,eq,slot]
  | _ => rfl

theorem Run.paid (run : Run p level minimum slice worker m j ks u n)
    (law : ListenerRules p worker m) (prior : Signal.Paid p worker j.pool xs) :
    Signal.Paid p worker u.pool (xs ++ ks.map slot) ∧
      u.pool.tasks.next ≤ j.pool.tasks.next + (ks.map slot).count 1 := by
  induction run generalizing xs with
  | nil => simpa using prior
  | @cons j v u now added k ks ev _ ih =>
    obtain ⟨step,cursor⟩ := ev.paid law prior
    rw [routeSlot] at step cursor
    obtain ⟨result,growth⟩ := ih step
    refine ⟨by simpa [List.append_assoc] using result,?_⟩
    have sum : (((now,k)::ks).map slot).count 1 =
        [slot (now,k)].count 1 + (ks.map slot).count 1 := by
      change ([slot (now,k)] ++ ks.map slot).count 1 = _
      rw [List.count_append]
    rw [sum]
    omega

theorem Run.gap (run : Run p level minimum slice worker m j ks u n)
    (law : ListenerRules p worker m) (prior : Signal.Paid p worker j.pool xs)
    (only : (ks.map slot).count 1 = 0) :
    ks.length + (xs.length - xs.count 1) ≤ (j.pool.tasks.next-2)*worker.steps := by
  obtain ⟨paid,cursor⟩ := run.paid law prior
  have cap := paid.total
  rw [only,Nat.add_zero] at cursor
  have upper := Nat.mul_le_mul_right worker.steps (Nat.sub_le_sub_right cursor 2)
  simp only [List.length_append,List.length_map,List.count_append,only] at cap
  have low := List.count_le_length (a := 1) (l := xs)
  omega

theorem Run.between (start : Run p level minimum slice worker m (Signal.fresh v) ls j n₀)
    (run : Run p level minimum slice worker m j ks u n) (law : ListenerRules p worker m)
    (only : (ks.map slot).count 1 = 0) :
    ks.length + (ls.length - (ls.map slot).count 1) ≤ (j.pool.tasks.next-2)*worker.steps := by
  have prior := (start.paid law (Signal.initial p worker v)).1
  simpa using run.gap law prior only

theorem Run.total (run : Run p level minimum slice worker m (Signal.fresh v) ks u n)
    (law : ListenerRules p worker m) :
    ks.length ≤ (ks.map slot).count 1 * (worker.steps+1) := by
  obtain ⟨paid,growth⟩ := run.paid law (Signal.initial p worker v)
  change u.pool.tasks.next ≤ 2 + (ks.map slot).count 1 at growth
  have upper := Nat.mul_le_mul_right worker.steps
    (show u.pool.tasks.next - 2 ≤ (ks.map slot).count 1 by omega)
  have cap := paid.total
  simp only [List.nil_append,List.length_map] at cap
  rw [Nat.mul_succ]
  omega

#print axioms routeSlot
#print axioms Run.paid
#print axioms Run.gap
#print axioms Run.between
#print axioms Run.total
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
