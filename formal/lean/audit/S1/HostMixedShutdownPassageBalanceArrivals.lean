import HostMixedShutdownPassageBalanceThree
import HostMixedShutdownWorkerArrivals

/-! The three-clock route certificate also pays the accounting
    obligation at every positive cap. A single atomic increment
    precedes the notification on each possible resumption. -/
namespace Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
open Schema Raw.Full Raw.Full.Goal
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
open Offset.Alone
open Mutex.Accept.Continuous

namespace Passage.Frontier
open Mutex.Accept

namespace ListenerSteps

namespace Balance

variable {p : Schema.Program} {worker : Raw.Budget} {m : Mutex.Machine}
    {w v : Mutex.Start} {n cap : Nat} {d : Continuous.Lock} {flag : Bool}

open Workers (arrivals Stops)
variable {rows : List Continuous.Counter}

theorem Job.arrived (law : Duration.ListenerRules p worker m) (inside : Duration.InWorker w)
    (hit : arrivals p worker n w = some rows) (stop : Stops p worker m rows 1) :
    Job m w true := by
  induction n using Nat.strongRecOn generalizing w rows with
  | ind n ih =>
    rw [Workers.arrivals] at hit
    cases atSite : locate p worker w with
    | none => simp [atSite] at hit
    | some plan =>
      have go := law.later w inside
      rw [Rounds.action,atSite] at go
      cases plan with
      | retire => simp [atSite] at hit
      | add i =>
        cases add : Continuous.counter p worker i w with
        | none => simp [atSite,add] at hit
        | some e =>
          simp [atSite,add] at hit
          subst rows
          simp only [add] at go
          exact .add go fun old valid =>
            .signal ((stop e (by simp) old valid).2 rfl).1
      | lock i =>
        cases n with
        | zero => simp [atSite] at hit
        | succ k =>
          simp only [atSite,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
            pure,Option.some.injEq] at hit
          obtain ⟨d,found,_,one,a,la,b,lb,c,lc,rfl⟩ := hit
          have cell : d.request.id = 1 := by
            by_cases h : d.request.id = 1
            · exact h
            simp [guard,h] at one
          apply Job.three found cell go
          · apply ih k (Nat.lt_succ_self k) (Duration.lockResume inside found 21) la
            exact fun e mem => stop e (by simp [mem])
          · apply ih k (Nat.lt_succ_self k) (Duration.lockResume inside found 22) lb
            exact fun e mem => stop e (by simp [mem])
          apply ih k (Nat.lt_succ_self k) (Duration.lockResume inside found 23) lc
          exact fun e mem => stop e (by simp [mem])

theorem Reports.arrived (law : Duration.ListenerRules p worker m)
    (inside : Duration.InWorker w) (hit : arrivals p worker n w = some rows)
    (stop : Stops p worker m rows (waiter cap)) : Reports p worker m cap w := by
  have value : waiter cap = 0 ∨ waiter cap = 1 := by unfold waiter; split <;> simp
  refine ⟨Workers.allArrivals law value inside hit stop,?_⟩
  intro pos
  rw [show waiter cap = 1 by simp [waiter,Nat.ne_of_gt pos]] at stop
  exact Job.arrived law inside hit stop

#print axioms Job.arrived
#print axioms Reports.arrived
end Balance
end ListenerSteps
end Passage.Frontier
end Reader.Limit.Decision.FirstWrap.Counter.Capacity.Polling.Shutdown.Joint
end Makoto.S1.HostLive.StaticFlow.CellStep.Constructor.Entry.Dispatch.Rules.Levels.Coverage.Transcript.Startup
