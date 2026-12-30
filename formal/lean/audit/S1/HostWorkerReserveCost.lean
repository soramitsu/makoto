import HostWorkerRefillComplete
import HostTaskEchoRetry

/-! Distinguish a checked ordinary deadline, a refused reservation
    and a quiet seven-tick return. Failure to find a plan is never
    sufficient to propose extra time. A positive waiter is not quiet. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
open Schema Raw.Full Raw.Full.Goal
open WorkerTurn (Config Mem)
open Constructor.Entry.Dispatch.Rules.Levels (workerAt diagnose WorkerStop workerIff)
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable {p : Schema.Program} {f : Func} {b big : Raw.Budget} {n k : Nat}
    {c y : Config} {m u : Mem} {w : Start} {d : Lock}

def cost (p : Schema.Program) (b : Raw.Budget) (w : Start) : Option Nat :=
  match locate p b w with
  | none => (diagnose p b w).map fun _ => b.steps + 1
  | some (.lock _) => (request p b w).map Prod.fst
  | some .retire => do
    let price := w.ctrl.ticks + 7
    guard (b.steps < price)
    let _ ← endAt p (atStep b price) w
    return price
  | some (.add _) => none

inductive Need (p : Schema.Program) (b : Raw.Budget) (w : Start) : Nat → Prop where
  | exhausted {c : Config} {m : Mem} (stop : WorkerStop p b w c m) : Need p b w (b.steps+1)
  | reserve {k n : Nat} {d : Lock} (cut : Demand p b w k n d) : Need p b w k
  | retirement {y : Config} (plan : locate p b w = some .retire)
      (short : b.steps < w.ctrl.ticks+7)
      (finished : endAt p (atStep b (w.ctrl.ticks+7)) w = some y) :
      Need p b w (w.ctrl.ticks+7)

theorem classified (hit : cost p b w = some k) : Need p b w k := by
  unfold cost at hit
  split at hit
  · obtain ⟨⟨c,m⟩,seen,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact .exhausted (workerIff.mp seen)
  · obtain ⟨⟨price,n,d⟩,seen,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact .reserve (requested seen)
  · rename_i plan
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Calls.guarded,
      Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,short,_,finished,rfl⟩ := hit
    exact .retirement plan short finished
  contradiction

theorem Need.short (h : Need p b w k) : b.steps < k := by
  cases h with
  | exhausted => exact Nat.lt_succ_self _
  | reserve cut => exact cut.short
  | retirement _ short => exact short

theorem Need.refused (h : Need p b w k) : Rounds.action p b w = .fault .invalid := by
  cases h with
  | exhausted stop => rw [Rounds.action,stop.missed]
  | reserve cut => exact cut.refused
  | retirement plan short =>
    rw [Rounds.action,plan]
    have absent : (endAt p b w).isSome = false := by
      cases hit : endAt p b w with
      | none => rfl
      | some z =>
        obtain ⟨_,_,ticks,bound,_⟩ := returned hit
        omega
    simp [absent]

#print axioms classified
#print axioms Need.short
#print axioms Need.refused
end Makoto.S1.HostLive.StaticFlow.CellStep.Mutex.Accept.Continuous.Refill.Automatic
